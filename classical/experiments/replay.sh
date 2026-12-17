#!/usr/bin/env bash
# Build in a fresh temporary directory. Keep assertions enabled.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work/check" "$work/planes" && rmdir "$work"' EXIT
compiler=${CXX:-g++}
python=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
"$compiler" --version | head -n 1
"$python" --version
compile() {
  "$compiler" -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all "$1" -o "$work/check"
}
echo '== envelope =='
compile dense_ratio/envelope.cpp
"$work/check" | tee "$work/planes"
(cd dense_ratio && "$python" last_row.py < "$work/planes")
cd exchanges/ratio_hybrid
for name in joined uniform uniform_near cross_regimes cyclic_diagonal
do
  echo "== $name =="
  compile "$name.cpp"
  "$work/check"
done
echo '== rational comparisons =='
"$python" uniform_constants.py
"$python" cross_checks.py
echo 'All requested arithmetic checks exited successfully.'
