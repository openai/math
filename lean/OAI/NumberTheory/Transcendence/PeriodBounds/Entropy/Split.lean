module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Control
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.TensorProjection

/-!
# Tensoring metric projection (§D6)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

open Split hiding projection

section

variable {A : Arena} {Q K : Type}

abbrev products : Set (A (Q × K)) := Split.products (W := Type)

lemma split_product (x : A (Q × K)) : splitState x ∈ products :=
  product ..

lemma split_part (x : A (Q × K)) : splitState x = part (W := Type) x := by
  obtain ⟨_,_⟩ := alphabets x
  apply part_choose (W := Type) x (splitPair x)
  intro h
  unfold splitPair
  exact dite_eq_left h

lemma projection (x : A (Q × K)) : Projects products x (splitState x) := by
  obtain ⟨_,_⟩ := alphabets x
  rw [split_part]
  exact Split.projection (W := Type) x

def flips : Flips A.S Q K :=
  ⟨A.flipPair, A.isometry_flipPair, A.tendsto_flipPair_iff⟩

end

lemma ok_split_proj {A : Arena} {Q K : Type} (x : A (Q × K)) (q : A Q) (k : A K) :
    dist x (splitState x) ^ 2 + dist (splitState x) (q ⊠ k) ^ 2 ≤ dist x (q ⊠ k) ^ 2 :=
  (projection x).sq_le (product q k)

lemma ok_dist_split {A : Arena} {Q K : Type} (x y : A (Q × K)) :
    dist (splitState x) (splitState y) ≤ dist x y :=
  (projection x).contract (projection y)

lemma ok_split_pack {A : Arena} {Q K : Type} (q : A Q) (k : A K) :
    splitState (q ⊠ k) = q ⊠ k :=
  ((projection _).unique (product q k) (by simp)).symm

lemma ok_split_run {A : Arena} {Q K R L : Type} (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
    splitState (run (e.prodCongr d) x) = run (e.prodCongr d) (splitState x) := by
  obtain ⟨_,_⟩ := alphabets x
  rw [split_part, split_part]
  exact part_par (W := Type) e d x

lemma ok_split_swap {A : Arena} {Q K : Type} (x : A (Q × K)) :
    splitState (run (Equiv.prodComm ..) x) = run (Equiv.prodComm ..) (splitState x) := by
  obtain ⟨_,_⟩ := alphabets x
  rw [split_part, split_part]
  exact part_swap (W := Type) x

lemma ok_split_shift {A : Arena} {Q K : Type} (x : A (Q × K)) (t : ℝ) :
    splitState (A.shift x t) = A.shift (splitState x) t := by
  obtain ⟨_,_⟩ := alphabets x
  rw [split_part, split_part, shift_def, shift_def, anchorLine_prod]
  exact part_shift _ _ (by rw [← anchorLine_prod]; exact A.parallel x) t

lemma ok_split_length {A : Arena} {Q K : Type} (x : A (Q × K)) :
    A.length (splitState x) = A.length x := by
  obtain ⟨_,_⟩ := alphabets x
  rw [split_part, length_def, length_def, anchorLine_prod]
  congr 1
  exact (part_parallel _ _ (by rw [← anchorLine_prod]; exact A.parallel x)).2

lemma ok_split_preserves {A : Arena} {Q K : Type}
    {s : Set (A (Q × K))} (hc : IsClosed s) (hg : Geoconvex s)
    (hf : ∀ n, Set.MapsTo (A.flipPair n) s s) :
    Set.MapsTo splitState s s := by
  intro x hx
  obtain ⟨_,_⟩ := alphabets x
  rw [split_part]
  exact part_preserves flips hc hg (.of_forall hf) hx

lemma ok_split_tensor {A : Arena} {Q K R L : Type} (x : A (Q × K)) (y : A (R × L)) :
    splitState (run (Equiv.prodProdProdComm ..) (x ⊠ y)) =
    run (Equiv.prodProdProdComm ..) (splitState x ⊠ splitState y) := by
  obtain ⟨_,_⟩ := alphabets x
  obtain ⟨_,_⟩ := alphabets y
  rw [split_part, split_part, split_part]
  exact tensor flips flips flips _ (.of_forall fun n => A.flipPair_pack n) x y

theorem proveSplitLaw : SplitLaw where
  split_proj := @ok_split_proj _
  dist_split := @ok_dist_split _
  split_pack := @ok_split_pack _
  split_length := @ok_split_length _
  split_shift := @ok_split_shift _
  split_run := @ok_split_run _
  split_tensor := @ok_split_tensor _
  split_swap := @ok_split_swap _
  split_preserves := @ok_split_preserves _

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof
