#!/usr/bin/env bash
# Source this script in the project directory before starting a check.
export LEAN_NUM_THREADS=1
gate() {
  while :; do
    local m=$(free -g)
    printf '%s %s\n%s\n' "$(date -Is)" "$1" "$m" >>.lake/logs/memory.log
    if awk '/^Mem:/ {exit !($NF >= 8)}' <<<"$m"; then return; fi
    sleep 30
  done
}
