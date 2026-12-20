module

public import OAI.NumberTheory.ShaAV.MX.Dimension
public import OAI.NumberTheory.ShaAV.MX.Packing

/-!
# Layout of packet slots

We use all jets in our chosen shape, with replications as needed.
At the Fekete scale our packet is deep (threshold
`H` considerably exceeds the array parameter `j`), giving
sufficiently small weight buckets for the layout.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.DynData

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw Filter

variable [NNData] {X : AV} (A : DynData X)

/-- Shape, including weight in degree units. -/
abbrev shape (l j : ℕ) : Shape where
  I := A.idx l j
  wt α := Finsupp.weight X.wt α.val / (X.e : ℝ)
  edge := (A.N l j + 1 : ℝ) / X.e

variable {l j : ℕ}

lemma shape_wt_nonneg (α : A.idx l j) : 0 ≤ (A.shape l j).wt α :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma shape_wt_lt (α : A.idx l j) : (A.shape l j).wt α < (A.shape l j).edge := by
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr X.e_pos)
  exact_mod_cast Nat.lt_succ_of_le α.property

lemma shape_edge_eq (hH : 1 ≤ A.H l j) :
    (A.shape l j).edge = A.H l j := by
  change (_ : ℝ)/_ = _
  rw [div_eq_iff (Nat.cast_pos.mpr X.e_pos).ne', mul_comm]
  exact_mod_cast Nat.sub_add_cancel (show 1 ≤ X.e * A.H l j from Nat.mul_pos X.e_pos hH)

private def bucket (l j : ℕ) (α : A.idx l j) : ℕ := ⌊(A.shape l j).wt α⌋₊

private lemma bucket_lt (α : A.idx l j) (k : ℕ) :
    A.bucket l j α < k ↔ Finsupp.weight X.wt α.val < X.e * k := by
  rw [bucket, Nat.floor_lt (A.shape_wt_nonneg α)]
  change (_ : ℝ) / X.e < _ ↔ _
  rw [div_lt_iff₀ (Nat.cast_pos.mpr X.e_pos), mul_comm]
  norm_cast

private lemma count_bucket {k : ℕ} (hk : k ≤ A.H l j) :
    Packing.count (A.bucket l j) k = X.e * (k + (X.g - 1)).choose X.g := by
  have hg := A.dim_pos
  by_cases h : k = 0
  · rw [h, Packing.count_zero, zero_add, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  have he := Nat.mul_pos X.e_pos (Nat.pos_of_ne_zero h)
  let e : {α // A.bucket l j α < k} ≃ Taylor.idx X.wt (X.e * k - 1) :=
    { toFun := fun x => ⟨x.1.val, by have := (A.bucket_lt _ _).mp x.2; omega⟩
      invFun := fun y => ⟨⟨y.val, y.property.trans (Nat.sub_le_sub_right
        (Nat.mul_le_mul_left _ hk) _)⟩, (A.bucket_lt _ _).mpr
        (y.property.trans_lt <| by omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Packing.count, Nat.card_congr e, show k + (X.g - 1) = k - 1 + X.g by omega]
  exact Taylor.card_idx_last hg X.e_pos (Nat.pos_of_ne_zero h)

private lemma bucket_bound (hH : 1 ≤ A.H l j)
    (hw : 2 * j * X.g ≤ A.H l j) (k : ℕ) :
    2 * j * Nat.card {x // A.bucket l j x = k} ≤ Nat.card (A.idx l j) := by
  have hend (α : A.idx l j) : A.bucket l j α < A.H l j := by
    rw [bucket, Nat.floor_lt (A.shape_wt_nonneg α), ← A.shape_edge_eq hH]
    exact A.shape_wt_lt α
  by_cases hk : k < A.H l j
  swap
  · letI : IsEmpty {x // A.bucket l j x = k} :=
      ⟨fun x => hk (x.2 ▸ hend x.1)⟩
    simp
  let r := X.g - 1
  have rg : r + 1 = X.g := Nat.sub_add_cancel A.dim_pos
  have hs := Packing.count_succ (A.bucket l j) k
  rw [A.count_bucket hk, A.count_bucket hk.le,
    show k + 1 + (X.g - 1) = k + r + 1 by omega] at hs
  have hcard : Nat.card {x // A.bucket l j x = k} = X.e * (k+r).choose r := by
    have hch := Nat.choose_succ_succ' (k+r) r
    rw [rg] at hch
    rw [hch, Nat.add_comm _ ((k+r).choose X.g), Nat.mul_add] at hs
    exact (Nat.add_left_cancel hs).symm
  let n := A.H l j - 1 + r
  have hn : n + 1 = A.H l j - 1 + X.g := by omega
  rw [hcard, Nat.card_eq_fintype_card, A.card_idx l j hH, ← hn,
    Nat.mul_left_comm (2*j) X.e]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ A.dim_pos
  rw [← Nat.mul_assoc, Nat.mul_comm X.g ((n + 1).choose X.g), ← rg,
    ← Nat.add_one_mul_choose_eq]
  exact Nat.mul_le_mul (by rw [rg, Nat.mul_comm X.g]; omega)
    (Nat.choose_mono _ (by omega))

private lemma idx_negligible (l : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, (Nat.card (A.idx l j) : ℝ) ≤
      ε * ((j : ℝ) * j^(A.u.dim+1)) := by
  let c := (X.e : ℝ) * A.rate l ^ X.g
  filter_upwards [A.card_idx_bound l,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c/ε)),
    eventually_ge_atTop 1] with j hj hc hj1
  rw [Nat.card_eq_fintype_card, A.dim, pow_succ, ← mul_assoc ε]
  apply hj.trans
  exact mul_le_mul ((div_le_iff₀' he).mp hc)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj1))
    (by positivity) (by positivity)

/-- Slots fit by replication with compatible weight flag. -/
theorem fit (l : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, FitsPad A.u.dim j (A.shape l j).wt
      (A.shape l j).edge (2 ^ l = A.u.dF) ε := by
  filter_upwards [A.H_ge l, (A.tendsto_H l).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0, A.idx_negligible l ε he] with j h hH hj hlow
  apply Packing.fitsPad (A.shape l j).wt (A.shape l j).edge _ _ hj hlow
  intro hf
  have hl : 2 ^ l ≠ A.u.D := hf.symm ▸ A.dF_lt.ne
  have hw : 2 * j * X.g ≤ A.H l j := by
    rw [← A.dim]
    money only [h, A.rate_coarse hl]
  refine ⟨fun x => ⟨A.shape_wt_nonneg x, ?_⟩, A.bucket_bound hH hw⟩
  rw [Nat.floor_lt (A.shape_wt_nonneg x), A.shape_edge_eq hH,
    Nat.floor_natCast, ← A.shape_edge_eq hH]
  exact A.shape_wt_lt x

end SAV.MX.DynData
