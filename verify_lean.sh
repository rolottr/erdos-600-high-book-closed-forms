#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
verify_project() (
    cd "$1"
    shift
    lean --version
    lake build "$@"
    for mod in "$@"; do
        lake env leanchecker "$mod"
    done
    python3 ../audit.py
)
case "${1:-all}" in
    camp5) verify_project camp5 E600 UpstreamCheck ;;
    consecutive_two) verify_project consecutive_two Half Extraction ;;
    all)
        verify_project camp5 E600 UpstreamCheck
        verify_project consecutive_two Half Extraction
        ;;
    *) echo "Expected camp5, consecutive_two or all" >&2; exit 2 ;;
esac
