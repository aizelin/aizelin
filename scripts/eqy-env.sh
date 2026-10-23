# Outils formels installés hors dépôt (voir docs/j2-synthese-ecp5.md §2 ter) : à sourcer.
FORMAL_TOOLS="${FORMAL_TOOLS:-$HOME/formal-tools}"
export PATH="$FORMAL_TOOLS/inst/bin:$FORMAL_TOOLS/bin:$PATH"
export LD_LIBRARY_PATH="$FORMAL_TOOLS/inst/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
