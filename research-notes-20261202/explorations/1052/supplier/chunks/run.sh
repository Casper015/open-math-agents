#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
case "${1:-all}" in
  --plan|--help|-h) exec python3 "$here/job.py" "$@" ;;
  all|split) ;;
  *) echo "Usage: $0 [all|split] or $0 --plan [all|split]" >&2; exit 2 ;;
esac
export ELAN_HOME="${ELAN_HOME:-/data/lean1052/elan}"
export PATH="$ELAN_HOME/bin:$PATH"
export LEAN_NUM_THREADS=1
cd -- "${FC_DIR:-/data/lean1052/fc}"
exec lake env python3 "$here/job.py" "$@"
