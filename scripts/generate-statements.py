#!/usr/bin/env python3
"""Generate Challenge.lean, Solution.lean and the theorem list of comparator.json.

The single source is scripts/Statements.lean.in. Directives on their own line:

  --@ challenge   following lines go to Challenge.lean only
  --@ solution    following lines go to Solution.lean only
  --@ proof       following lines are the proof (Solution); Challenge gets `  sorry`
  --@ end         back to lines shared by both files

Theorem names are the `theorem` declarations of the template, in namespace AveragedCuts.
With --check, the script only verifies that the generated files are up to date.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = ROOT / "scripts/Statements.lean.in"
NAMESPACE = "AveragedCuts"


def generate():
    challenge, solution, names = [], [], []
    mode = "both"
    for line in TEMPLATE.read_text().splitlines():
        directive = line.strip()
        if directive.startswith("--@"):
            word = directive[3:].strip()
            if word not in {"challenge", "solution", "proof", "end"}:
                raise SystemExit(f"Unknown directive: {line}")
            if word == "proof":
                challenge.append("  sorry")
            mode = "both" if word == "end" else word
            continue
        match = re.match(r"theorem (\S+)", line)
        if match:
            names.append(f"{NAMESPACE}.{match.group(1)}")
        if mode in {"both", "challenge"}:
            challenge.append(line)
        if mode in {"both", "solution", "proof"}:
            solution.append(line)
    if mode != "both":
        raise SystemExit("Unterminated directive block")
    return "\n".join(challenge) + "\n", "\n".join(solution) + "\n", names


def main():
    check = "--check" in sys.argv[1:]
    challenge, solution, names = generate()
    config_path = ROOT / "comparator.json"
    config = json.loads(config_path.read_text())
    config["theorem_names"] = names
    outputs = {
        ROOT / "Challenge.lean": challenge,
        ROOT / "Solution.lean": solution,
        config_path: json.dumps(config, indent=2, ensure_ascii=False) + "\n",
    }
    stale = [p.name for p, text in outputs.items() if not p.is_file() or p.read_text() != text]
    if check:
        if stale:
            raise SystemExit(f"Out of date, run scripts/generate-statements.py: {', '.join(stale)}")
        return
    for path, text in outputs.items():
        path.write_text(text)
    print(f"Generated {len(names)} theorems: {', '.join(names)}")


if __name__ == "__main__":
    main()
