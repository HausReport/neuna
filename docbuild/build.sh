#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
# This checkout has no Git remote; local links avoid doc-gen4's GitHub lookup.
# Set DOCGEN_SRC=github after configuring a GitHub remote if publishing docs.
export DOCGEN_SRC="${DOCGEN_SRC:-file}"
exec lake build Neuna:docs "$@"
