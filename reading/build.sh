#!/bin/sh
# Offline one-directory build. Run from anywhere. All new files go under $1.
set -eu
umask 077
if [ "$#" -ne 1 ]; then
    printf '%s\n' 'Usage: sh build.sh NEW_DIRECTORY' >&2
    exit 2
fi
src=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
: "${TECTONIC_CACHE_DIR:?set an absolute path to a populated offline Tectonic cache}"
case "$TECTONIC_CACHE_DIR" in
    /*) test -d "$TECTONIC_CACHE_DIR/bundles" ;;
    *) printf '%s\n' 'An absolute cache path is required' >&2; exit 2 ;;
esac
engine=${TECTONIC:-tectonic}
case "$engine" in
    /*) test -x "$engine" ;;
    *) engine=$(command -v "$engine") ;;
esac
mkdir "$1"
dest=$(CDPATH='' cd -- "$1" && pwd)
cd "$dest"
mkdir cache tmp home
cp -R "$TECTONIC_CACHE_DIR/bundles" cache/
if test -d "$TECTONIC_CACHE_DIR/formats"; then cp -R "$TECTONIC_CACHE_DIR/formats" cache/; fi
cp "$src"/*.tex .
export TECTONIC_CACHE_DIR="$dest/cache" XDG_CACHE_HOME="$dest/cache"
export TMPDIR="$dest/tmp" TMP="$dest/tmp" TEMP="$dest/tmp" HOME="$dest/home"
export SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1 TZ=UTC
if ! "$engine" --untrusted --only-cached --keep-logs --keep-intermediates manuscript.tex >build.log 2>&1; then
    cat build.log >&2
    exit 1
fi
test -s manuscript.pdf
if grep -iE 'Overfull|Underfull|Missing character|undefined references|Citation .* undefined|Reference .* undefined|multiply defined|LaTeX Error|Warning:' manuscript.log build.log; then
    printf '%s\n' 'Review the build transcript before using this PDF' >&2
    exit 1
fi
printf '%s\n' "$dest/manuscript.pdf"
