Set Warnings "-bad-template-constraint,-deprecated-transitive-library-file".
Generalizable All Variables.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Auto Template Polymorphism.

Require Import Hylo.Hylo.
Require Import Hylo.Examples.BTree.
Require Import Hylo.Extraction.Specialise.
From Stdlib Require Import List Uint63.

(* ------------------------------------------------------------------ *)
(* 1. Quicksort's divide (the coalgebra) and conquer (the algebra)     *)

Definition merge : App (TreeF unit int) (list int) ~> list int :=
  morph_of (fun x : App (TreeF unit int) (list int) =>
    let (sx, kx) := x in
    match sx return (Container.Pos (TreeF unit int) sx -> _) -> _ with
    | Leaf _ _ => fun _ => nil
    | Node _ h => fun k => List.app (k (posL h)) (h :: k (posR h))
    end kx).

Open Scope uint63_scope.
Definition c_split (x : list int) : App (TreeF unit int) (list int) :=
  match x with
  | nil => a_leaf tt
  | cons h t =>
      let (l, r) := List.partition (fun x => x <? h) t in
      a_node h l r
  end.
Arguments c_split x /.
Close Scope uint63_scope.

(* Termination *)
Lemma split_fin : respects_relation c_split (@length int) lt.
Proof.
  intros [|h t] p; simpl in *; try (apply (dom_leaf _ p)).
  rewrite PeanoNat.Nat.lt_succ_r; revert p; rewrite List.partition_as_filter.
  intros []; simpl in *; destruct val; apply List.filter_length_le.
Qed.

Definition tsplit : RCoalg (TreeF unit int) (list int)
  := mk_wf_coalg wf_lt split_fin.

(* ------------------------------------------------------------------ *)
(* 2. Doubling *)

Definition Lmap {A B} (f : A ~> B) (x : list A) : list B := List.map f x.

Ltac eq_args :=
  try to_eq; repeat (f_equal; auto with ffix; try apply bool_irrelevance).

Lemma Lmap_merge (f : int ~> int)
  : Lmap f \o merge =e merge \o natural (nt_shape id f) \o fmap (Lmap f).
Proof.
  intros [[n|n] kx]; simpl in *; auto with *.
  unfold Lmap, posL, posR; rewrite map_app; simpl; eq_args.
Qed.

Definition tsplit_k : CCoalg tsplit.
Proof. cps_from_coalg. Defined.

#[local] Hint Unfold merge tsplit c_split tsplit_k : unfold_code.

Open Scope uint63_scope.
Definition times_two (x : int) : int := 2 * x.
Arguments times_two x /.
Close Scope uint63_scope.

Lemma map_merge_fusion
  : Lmap times_two \o cata merge
    =e hylo (merge \o natural (nt_shape id times_two)) l_out.
Proof.
  apply hylo_uniq.
  rewrite fmap_comp; arewrite <- (Lmap_merge times_two).
  arewrite <- (cata_unfold merge); reflexivity.
Qed.

#[local] Hint Unfold times_two : unfold_code.

(* ------------------------------------------------------------------ *)
(* 3. calculation *)

Derive qsort_times_two
  in (Lmap times_two \o cata merge \o rana tsplit =e morph_of qsort_times_two)
  as qsort_times_two_calc.
Proof.
  rewrite map_merge_fusion.
  rewrite hylo_ana, deforest by apply l_out_in.
  rewrite <- (hylo_cps_hylo _ tsplit_k).
  finished.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Extraction *)

Extraction qsort_times_two.
Print Assumptions qsort_times_two_calc.

Eval vm_compute in qsort_times_two (7 :: 1 :: 8 :: 2 :: 10 :: 8 :: 1 :: nil)%uint63.

(* ------------------------------------------------------------------
(* 5. *)

Open Scope uint63_scope.
Definition negate (x : int) : int := 0 - x.
Arguments negate x /.
Close Scope uint63_scope.

Derive qsort_negate
  in (cata merge \o rana tsplit \o Lmap negate =e morph_of qsort_negate)
  as qsort_negate_calc.
Proof.
  rewrite hylo_cata, hylo_ana, deforest by apply l_out_in.
  rewrite (@hylo_fusion_r _ _ _ _ _ _ _ _ _ _ tsplit merge tsplit (Lmap negate)).
  Show 2.
Abort. *)
