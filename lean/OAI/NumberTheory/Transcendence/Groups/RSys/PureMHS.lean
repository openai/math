module

public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Pure systems with mixed Hodge structure

Conjugation swaps Hodge indices. The Weil operator is real.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open Function (Exact Injective Surjective)

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I} {w v : ℤ}
variable {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}

lemma PureWeight.conjSub_hodgePiece (hp : X.PureWeight h w) (hx : X.IsMHS h) (i) :
    conjSub (X.hodgePiece h i) = X.hodgePiece h i.swap := by
  have aux (p q : ℤ) : conjSub (X.hodgePiece h (p,q)) ≤ X.hodgePiece h (q,p) := by
    by_cases he : w = p + q
    · have h := hx.mhs.conjSub_piece_le q p
      rw [hx.mhs_piece] at h
      refine h.trans (sup_le le_rfl (DirectSum.part_le fun j hj => ?_))
      rw [hp.hodgePiece_eq_bot (by omega)]
      exact bot_le
    · rw [hp.hodgePiece_eq_bot he, map_bot]
      exact bot_le
  obtain ⟨p,q⟩ := i
  refine le_antisymm (aux p q) ?_
  simpa only [conjSub_conjSub, Prod.swap_prod_mk] using conjSub.monotone (aux q p)

lemma hodgeChar_star_swap (i : ℤ × ℤ) (z : HT) :
    star (hodgeChar i z) = hodgeChar i.swap (star z.swap) := by
  rw [hodgeChar_apply, hodgeChar_apply, star_mul, star_zpow₀, star_zpow₀]
  rfl

lemma PureWeight.twist_conj (hp : X.PureWeight h w) (hx : X.IsMHS h) (z : HT) :
    twist Complex.conjAe.toRingEquiv (X.T (h z)) = X.T (h (star z.swap)) := by
  apply Units.ext
  apply hx.exhausts.ext
  intro i v hv
  have hv' : star v ∈ X.hodgePiece h i.swap := by
    rw [← hp.conjSub_hodgePiece hx, mem_conjSub, star_star]
    exact hv
  rw [mem_hodgePiece.mp hv]
  calc
    _ = star ((X.T (h z)).val *ᵥ star v) := by
      have h := twist_matrix_mulVec Complex.conjAe.toRingEquiv (X.T (h z)).val (star v)
      rw [show twist _ (star v) = v from star_star v] at h
      exact h.symm
    _ = _ := by rw [mem_hodgePiece.mp hv', star_smul, hodgeChar_star_swap, star_star,
      Prod.swap_swap]

lemma PureWeight.twist_weil (hp : X.PureWeight h w) (hx : X.IsMHS h) :
    twist Complex.conjAe.toRingEquiv (X.T (h weilParam)) = X.T (h weilParam) := by
  have e : star weilParam.swap = weilParam := by
    ext <;> simp [weilParam]
  rw [hp.twist_conj hx, e]

end OAI.NumberTheory.Transcendence.Groups.RSys
