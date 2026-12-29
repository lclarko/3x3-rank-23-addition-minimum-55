# The minimum is 55 additions

[Read the 52-page paper](manuscript.pdf) · [BibTeX](CITATION.bib) · [Check the tables](../evidence/README.md)

The main text occupies pages 1–21, the integrated appendices pages 22–51, and the references and author disclosure page 52. The entry point is [manuscript.tex](manuscript.tex). [references.tex](references.tex) contains the bibliography. The [source locators](../evidence/source-locators.tsv) expand the stars on pages 49–51 into 167 precise addresses in the cited Lean statements.

## Rebuild the paper

From the repository root, use Tectonic 0.17.0 with a populated offline cache. If Tectonic is on the search path, only the cache variable is needed. The destination must be new.

~~~sh
export TECTONIC_CACHE_DIR=/absolute/path/to/tectonic-cache
sh reading/build.sh ../build-minimum55
cmp reading/manuscript.pdf ../build-minimum55/manuscript.pdf
~~~

The cache must contain the `bundles` directory and may contain `formats`. For a first build on a machine without a cache, a normal Tectonic build in a separate writable copy of `reading/` can populate the cache using the network. Use `TECTONIC` to select a specific executable. The supplied build script only uses cached resources. It copies them to the destination, fixes the build time and checks the transcript for unresolved references, missing characters and box warnings. Identical PDF bytes require the same engine and resources.

The ten `*-data.tex` files supply the printed numerical material. [bounds-layout.tex](bounds-layout.tex) sets all 496 entries from [bounds-data.tex](bounds-data.tex) in three blocks per page. The [reader check](../evidence/quick.py) reads the TeX data, independently of the PDF build.
