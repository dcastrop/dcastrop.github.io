(* Demo: maximum segment sum, from the quadratic specification to a linear
   fold, calculated in Rocq and extracted. Slides: "Monoid Algebras",
   "Maximum Segment Sum". The definitions are those of the library's
   examples/MSS.v. Step through it in VS Code (VsRocq); see README.md. *)
Set Warnings "-bad-template-constraint,-disj-pattern-notation".
Set Warnings "-deprecated-transitive-library-file".
Generalizable All Variables.
Set Implicit Arguments.
Unset Strict Implicit.

Require Import Hylo.Hylo.
Require Import Hylo.Lists.
Require Import Hylo.Extraction.Specialise.
Require Import Hylo.Extraction.ExtrBigint.

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. The max-plus semiring on option Z (None is minus infinity)       *)

Definition omax (x y : option Z) : option Z :=
  match x, y with
  | None, _ => y
  | _, None => x
  | Some a, Some b => Some (Z.max a b)
  end.

Definition oplus (x y : option Z) : option Z :=
  match x, y with
  | Some a, Some b => Some (a + b)
  | _, _ => None
  end.

Ltac ocases :=
  intros; repeat match goal with x : option Z |- _ => destruct x end;
  simpl; try reflexivity; try lia.

Program Definition max_monoid : Monoid (option Z) :=
  {| skip := None; par := morph_of (fun x => morph_of (omax x)) |}.
Solve All Obligations with ocases.

Program Definition plus_monoid : Monoid (option Z) :=
  {| skip := Some 0; par := morph_of (fun x => morph_of (oplus x)) |}.
Solve All Obligations with ocases.

Program Definition maxplus : Semiring (option Z) :=
  {| sadd := max_monoid; smul := plus_monoid |}.
Solve All Obligations with ocases.

(* ------------------------------------------------------------------ *)
(* 2. The specification: the maximum of the sums of all segments       *)

Definition maximum : list (option Z) ~> option Z := reduce max_monoid id.
Definition sum : list (option Z) ~> option Z := reduce plus_monoid id.

Definition segs : list (option Z) ~> list (list (option Z)) :=
  concat \o lmap inits \o tails.

Definition some_m : Z ~> option Z := morph_of Some.

Definition mss : list Z ~> option Z :=
  maximum \o lmap sum \o segs \o lmap some_m.

(* Horner's rule, for any semiring *)
Definition odot := horner_step maxplus.

Lemma horner_mss : maximum \o lmap sum \o inits =e foldr odot (Some 0).
Proof. apply (horner maxplus). Qed.

(* [tup] stays folded, and is inlined by extraction: it binds the recursive
   result once *)
Extraction Inline tup.
#[local] Hint Unfold odot horner_step maxplus max_monoid plus_monoid tup_step
  some_m : unfold_code.

(* ------------------------------------------------------------------ *)
(* 3. The calculation: step through it, one rewrite at a time          *)

Derive mss_linear in (mss =e morph_of mss_linear) as mss_calc.
Proof.
  unfold mss, segs.
  (* map promotion: the sums move inside concat *)
  arewrite (map_promotion sum).
  (* reduce promotion: maximum of a concat is maximum of the maxima *)
  arewrite (reduce_promotion max_monoid).
  (* group the two maps over the tails, then the three over the inits *)
  arewrite (lmap_comp maximum (lmap sum)).
  arewrite (lmap_comp (maximum \o lmap sum) inits).
  (* Horner's rule, in the max-plus semiring *)
  rewrite horner_mss.
  (* scan lemma: a map of folds over the tails is a scan *)
  arewrite (scan_lemma odot (Some 0)).
  (* tupling: the maximum and the scan in a single pass *)
  arewrite (scan_tupling max_monoid odot (Some 0)).
  (* fuse the initial map (Some) into the fold *)
  arewrite (foldr_lmap (tup_step max_monoid odot) some_m (Some 0, Some 0)).
  finished.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. What comes out, what it depends on, and a run                    *)

Extraction mss_linear.
Print Assumptions mss_calc.

(* Bentley's example: the answer is 59 + 26 - 53 + 58 + 97 = 187 *)
Definition bentley : list Z :=
  31 :: -41 :: 59 :: 26 :: -53 :: 58 :: 97 :: -93 :: -23 :: 84 :: nil.

Eval vm_compute in mss_linear bentley.  (* linear *)
Eval vm_compute in mss bentley.         (* the specification: cubic *)
