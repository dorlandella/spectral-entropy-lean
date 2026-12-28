#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake build Solution
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
lake env lean -DwarningAsError=true Audit.lean > "$tmp"
python3 - "$tmp" <<'PY'
import re,sys,pathlib
pat=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
found=re.findall(pat,pathlib.Path(sys.argv[1]).read_text())
data={name:sorted(axioms.split(', ') if axioms else []) for name,axioms in found}
allow={'propext','Quot.sound','Classical.choice'}
assert len(found)==len(data)==245
assert all(set(ax)<=allow for ax in data.values())
report=''.join(f"{name}: {', '.join(ax) or '(none)'}\n" for name,ax in sorted(data.items()))
assert report==pathlib.Path('evidence/axiom-report.log').read_text()
print('PASS: all 245 axiom reports match the recorded allowlisted results.')
PY
