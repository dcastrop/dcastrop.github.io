# Demos: QSort fused, MSS, Knapsack

Three independent files, one per calculation in Part III. Open whichever
one you need; nothing has to run in sequence. Each one includes its
definitions, and its `Derive` has one rewrite per line, with a comment above
each, so you can step through it and show the goal after each rewrite. Each
ends with `Extraction`, `Print Assumptions` and an `Eval vm_compute` run.

| File           | Calculation                                              | Slides |
|----------------|----------------------------------------------------------|--------|
| `QSortFused.v` | `Lmap times_two \o cata merge \o rana tsplit` to a single recursive function (fusion, deforestation, CPS); then a false side condition (`hylo_fusion_r` with the wrong `h2`), shown with `Show 2` and ending in `Abort` | "Fusing a Map into Quicksort" to "Quicksort in CPS" |
| `MSS.v`        | maximum segment sum: the cubic `maximum \o lmap sum \o segs` to a linear `foldr` (promotion, Horner in max-plus, scan lemma, tupling) | "Monoid Algebras", "Maximum Segment Sum" |
| `Knapsack.v`   | unbounded knapsack: the exponential hylo to a loop over an array (`reenumerate`, `dyna_loop`) | "Dynamic Programming: Knapsack" to "Knapsack: Extracted Code" |

`QSortFused.v` is the general deck's `demo/Demo.v` with a run added. There,
`Fail rewrite deforest` is the wrong step: delete `Fail` live and Rocq
answers `Found no subterm matching "hylo ?g2 ?h2 \o hylo ?g1 ?h1"`.
`MSS.v` and `Knapsack.v` follow the library's `examples/MSS.v` and
`examples/Knapsack.v`, with comments and runs added.

Runs: `qsort_times_two [7;1;8;2;10;8;1]` gives `[2;2;4;14;16;16;20]`;
`mss_linear` and `mss` on Bentley's list both give `Some 187`;
`knapsack_arr` and `knapsack_naive` on 4 items with capacity 10 both give 15.

`Print Assumptions` returns nothing for MSS. For QSort and Knapsack it lists
only the axioms of Rocq's primitive integers and arrays.

## Setup

The demos need the post-ITP library (`Derive`, `arewrite`, `finished`,
`hylo_cps_hylo`, `dyna_loop`), built with `dune build`. By default the
Makefile uses the copy in `arrays-as-hylos/deps/rocq-hylomorphisms`. To use
another checkout, run `make HYLO=<checkout>/_build/default`.

    make              # writes _RocqProject, compiles all three (capped at 3G)
    make qsort        # or: make mss, make knapsack

Then open a file in VS Code (VsRocq reads `_RocqProject`). If a demo fails
during the talk, the slides show the same steps.
