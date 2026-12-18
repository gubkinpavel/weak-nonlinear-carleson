#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
if [[ ! -f Solution.lean ]]; then
  echo "Solution.lean is pending the proof of the bounded-support prefix estimate." >&2
  exit 1
fi

# Register the kernels bundled with the toolchain, as in PalomarTemplate.
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
from pathlib import Path
import sys

destination, prefix = map(Path, sys.argv[1:])
config = json.loads(Path("comparator.json").read_text())
if "external_kernels" in config:
    raise SystemExit("Palomar supplies external_kernels separately")
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [str(prefix / "bin/nanoda_bin")],
    "con-ron": [str(prefix / "bin/con-ron")],
}
destination.write_text(json.dumps(config))
PY
lake comparator --config "$config"
