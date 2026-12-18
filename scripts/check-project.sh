#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

python3 scripts/generate-statements.py --check

python3 - <<'PY'
import json
from pathlib import Path
import re
import tomllib

root = Path(".")
lakefiles = [p for p in (root / "lakefile.toml", root / "lakefile.lean") if p.is_file()]
if len(lakefiles) != 1:
    raise SystemExit("Expected exactly one root Lakefile")
manifest = json.loads((root / "lake-manifest.json").read_text())
for package in manifest["packages"]:
    if package["type"] != "git" or not re.fullmatch(r"[a-f0-9]{40}", package["rev"]):
        raise SystemExit(f"Unpinned package: {package['name']}")
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
if lakefiles[0].suffix == ".toml":
    lake = tomllib.loads(lakefiles[0].read_text())
    mathlib_requirement = next(p for p in lake["require"] if p["name"] == "mathlib")
    if mathlib_requirement["rev"] != mathlib["rev"]:
        raise SystemExit("Lakefile and manifest disagree on the Mathlib revision")
cached_toolchain = root / ".lake/packages/mathlib/lean-toolchain"
if cached_toolchain.is_file() and cached_toolchain.read_text().strip() != (root / "lean-toolchain").read_text().strip():
    raise SystemExit("Lean toolchain differs from the checked-out Mathlib toolchain")

config = json.loads((root / "comparator.json").read_text())
if (config["challenge_module"], config["solution_module"]) != ("Challenge", "Solution"):
    raise SystemExit("Expected the two root modules in comparator.json")
if set(config["permitted_axioms"]) != {"propext", "Quot.sound", "Classical.choice"}:
    raise SystemExit("Comparator axiom allowlist differs from the Palomar allowlist")
if "external_kernels" in config or not config["theorem_names"]:
    raise SystemExit("Comparator requires theorem names and supplies trusted kernels separately")

for source in root.rglob("*.lean"):
    if {".lake", ".git"}.intersection(source.parts):
        continue
    if source.is_symlink() or not source.is_file():
        raise SystemExit(f"{source}: expected a regular source file")
    data = source.read_bytes()
    limit = 1000 if source == Path("Challenge.lean") else 10000
    if len(data.splitlines()) > limit or (source == Path("Challenge.lean") and len(data) > 102400):
        raise SystemExit(f"{source}: exceeds the Palomar size limit")
    if source.name != "lakefile.lean" and data.splitlines()[:1] != [b"module"]:
        raise SystemExit(f"{source}: expected a module header on the first line")
PY

ruby -ryaml -e '
  data = YAML.safe_load_file("formalization.yaml")
  abort "Expected metadata version v0.4" unless data.fetch("version") == "v0.4"
  %w[project classification sources status automation fidelity review alignment].each do |key|
    abort "Missing metadata section: #{key}" if data.fetch(key).empty?
  end
  data.fetch("sources").each do |source|
    abort "Source title is empty" if source.fetch("title").strip.empty?
    unless %w[formalizes adapts independently-proves background other].include?(source.fetch("relationship"))
      abort "Invalid relationship for #{source.fetch("title")}"
    end
  end
  %w[sorry_count sorry_in_definitions].each do |key|
    value = data.fetch("status").fetch(key)
    abort "#{key} must be a nonnegative integer" unless value.is_a?(Integer) && value >= 0
  end
'

lake build
