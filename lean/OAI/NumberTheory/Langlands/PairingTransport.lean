module

public import OAI.NumberTheory.Langlands.HideBook
public import OAI.NumberTheory.Langlands.Quasi

/-!
# Pairing in quasi-additive coordinates

When a reading is exactly a subgroup reading after a change of coordinates
which is quasi-additive with controlled loss, we can pair the negative point
against a positive test reading hiding some other body. Importantly, the error
does not depend on the latter body's volume or covolume, only the size (hidden
volume) of the first reading and the losses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

def relabelConst : ℝ := 38 * hideConst + Real.sqrt (38 * hideConst) + 56

theorem relabelConst_pos : 0 < relabelConst := by
  have := hideConst_pos
  unfold relabelConst; positivity

variable {W V : Type}

theorem Reading.comap_symm_comap (r : Reading W) (e : W ≃ V) :
    (r.comap e.symm).comap e = r := by ext; simp

namespace Book.Sparse

open Combinatorics.Langlands

private theorem finish {D h t d d' p : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hd : |d - d'| ≤ 56 * D)
    (hp : |p + t * d'| ≤
      t * (hideConst * (38*D) + Real.sqrt (hideConst * (38*D) * h))) :
    |p + t * d| ≤ relabelConst * t * (D + Real.sqrt (D * h)) := by
  have := hideConst_pos
  have hs : hideConst * (38 * D) * h = 38 * hideConst * (D * h) := by ring
  rw [hs, Real.sqrt_mul (by positivity)] at hp
  have horr : |t * (d - d')| ≤ t * (56 * D) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hd ht
  rw [show p + t*d = (p + t*d') + t * (d-d') by ring]
  refine ((abs_add_le ..).trans (add_le_add hp horr)).trans ?_
  unfold relabelConst
  have h₁ : 0 ≤ t * Real.sqrt (38 * hideConst) * D := by positivity
  have h₂ : 0 ≤ t * (38 * hideConst + 56) * Real.sqrt (D * h) := by positivity
  linear_combination h₁ + h₂

variable [AddCommGroup W] [AddCommGroup V] [Finite W] [Finite V]

omit [Finite W] in
private theorem drift_sub (H : AddSubgroup V) {A : Body W} (B : Body W)
    (e : W ≃ V) {D : ℝ} (he : 1 + quasiLoss e ≤ 3 * D)
    (ha : (Body.subgroup H).gap (A.push e) ≤ 38 * D) :
    |A.drift B - (Body.subgroup H).drift (B.push e)| ≤ 56 * D := by
  let A' := A.push e
  let C := Body.subgroup H
  have h : |A'.drift (B.push e) - C.drift (B.push e)| ≤ C.gap A' := by
    rw [abs_sub_le_iff]
    constructor
    · rw [C.gap_comm]
      linear_combination A'.drift_triangle C (B.push e) + A'.drift_le_gap C
    · linear_combination C.drift_triangle A' (B.push e) + C.drift_le_gap A'
  apply (abs_sub_le _ (A'.drift (B.push e)) _).trans
  rw [abs_sub_comm (A.drift B)]
  refine (add_le_add (A.abs_drift_push_sub_le B e.injective) (h.trans ha)).trans ?_
  linear_combination 6 * he

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]

theorem pairing_relabel {b : Book W X} (h : b.Sparse) (hp : TwoChainPages)
    (e : W ≃ V) (H : AddSubgroup V) {r s : Reading W}
    (hrH : r.comap e.symm = Reading.coset H)
    {D : ℝ} (hd : digitLoss W ≤ D) (he : quasiLoss e ≤ 2 * D)
    {A B : Body W} (hr : r.hideCost A ≤ 17 * D) (hs : s.hideCost B ≤ 17 * D) :
    |pairing (b r.negPoint) (b s.point) + b.rate * A.drift B| ≤
      relabelConst * b.rate * (D + Real.sqrt (D * r.hidden)) := by
  have hD := (one_le_digitLoss W).trans hd
  have he' : 1 + quasiLoss e ≤ 3 * D := by linear_combination he + hD
  have cost {q : Reading W} {A : Body W} (hq : q.hideCost A ≤ 17 * D) :
      (q.comap e.symm).hideCost (A.push e) ≤ 38 * D := by
    have hi := (le_abs_self _).trans (q.abs_hideCost_comap_sub_le A e)
    linear_combination hi + hq + 7 * he'
  have hgap := cost hr
  rw [hrH, Reading.hideCost_coset] at hgap
  refine finish (zero_le_one.trans hD) b.rate_nonneg (drift_sub H B e he' hgap) ?_
  have hd' : digitLoss V ≤ 38 * D := by rw [← digitLoss_congr e]; linarith only [hd, hD]
  have hpair := (h.relabel e).pairing_hide hp hd' H (cost hs)
  rw [relabel_apply, relabel_apply, ← Reading.negPoint_comap, ← Reading.point_comap,
    ← Reading.hidden_coset, ← hrH, Reading.comap_symm_comap, Reading.comap_symm_comap,
    Reading.hidden_comap] at hpair
  exact hpair

end Book.Sparse
end OAI.NumberTheory.Langlands
