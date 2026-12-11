# Checks the three demos against a built rocq-hylomorphisms (dune build),
# and writes the _RocqProject that VsRocq / rocq-lsp read. Override HYLO for
# another checkout, MEM for another memory cap.
#   make            all three
#   make qsort      (or mss, knapsack) just one
HYLO  ?= $(HOME)/Work/Repos/Mechanisation/HYLO/arrays-as-hylos/deps/rocq-hylomorphisms/_build/default
MEM   ?= 3G
FLAGS  = -R $(HYLO)/theories Hylo -R $(HYLO)/examples Hylo.Examples \
         -R $(HYLO)/extraction-setup Hylo.Extraction
ROCQ   = systemd-run --user --scope -p MemoryMax=$(MEM) -p MemorySwapMax=0 \
         timeout 600 rocq compile $(FLAGS)

check: qsort mss knapsack

qsort: _RocqProject
	$(ROCQ) QSortFused.v
mss: _RocqProject
	$(ROCQ) MSS.v
knapsack: _RocqProject
	$(ROCQ) Knapsack.v

_RocqProject: Makefile
	printf '%s\n' '-R $(HYLO)/theories Hylo' \
	  '-R $(HYLO)/examples Hylo.Examples' \
	  '-R $(HYLO)/extraction-setup Hylo.Extraction' > $@

clean:
	rm -f _RocqProject *.vo *.vok *.vos *.glob .*.aux .lia.cache .nia.cache
	rm -rf .coq-native

.PHONY: check qsort mss knapsack clean
