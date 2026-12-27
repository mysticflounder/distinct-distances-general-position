#!/bin/bash
# Build every figure of the paper as a vector PDF in this directory.
# Needs uv (Python runs in a throwaway environment with matplotlib and numpy)
# and a TeX installation (the figures use usetex).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY=(uv run --no-project --with matplotlib --with numpy python -I)
for name in fig_examples fig_circles_around_p fig_isosceles fig_bounds fig_diameter fig_rings \
            fig_shell fig_match fig_tables; do
  echo "== $name"
  "${PY[@]}" "$HERE/src/$name.py"
done
echo "done: $(ls "$HERE"/fig_*.pdf | wc -l | tr -d ' ') PDFs in $HERE"
