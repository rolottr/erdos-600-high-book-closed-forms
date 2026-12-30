#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 verify.py
python3 verify.py --self-test
"${CXX:-g++}" -std=c++17 -O3 verify_independent.cpp -o "$work/independent"
"$work/independent"

expect_failure() {
    local status=0
    python3 "$@" > "$work/planted" || status=$?
    cat "$work/planted"
    [[ $status == 10 ]] && grep -q '^VIOLATION:' "$work/planted"
}
python3 gate0/constructions/verify.py
expect_failure gate0/constructions/verify.py --self-test
python3 gate0/constructions/verify.py --self-test --control
for packet in atlas geometry; do
    python3 "gate0/$packet/verify.py"
    python3 "gate0/$packet/verify.py" --self-test
done
expect_failure gate0/atlas/verify.py --self-test-fail
expect_failure gate0/geometry/verify.py --plant-violation
echo "All compute checks passed."
