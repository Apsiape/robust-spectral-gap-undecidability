#!/bin/bash
# The comparator clears its environment. Keep every sandbox and set the worker limit inside it.
set -euo pipefail
export PATH="$PWD/.lake/bin:/usr/local/bin:/usr/bin:/bin"
source scripts/gate.sh
args=()
while [[ $# -gt 0 && $1 != -- ]]; do args+=("$1"); shift; done
test "$1" = --
gate "comparator ${2##*/} ${3:-}"
exec bwrap "${args[@]}" --setenv LEAN_NUM_THREADS 1 "$@"
