module

public import OAI.NumberTheory.Langlands.ED.Code.Vector

/-!
# Large diagonal shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Matrix

namespace Marker.Swell

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

def diag₂ (d : ℤ) : M := !![d,0;0,d]

lemma diag_symm (d : ℤ) : (diag₂ d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma deg_pos {B : M} (hs : B.IsSymm) (hd : 0 < B.det) (ha : 0 < B 0 0)
    (p) (hp : p ≠ 0) : 0 < deg B p := by
  apply pos_of_mul_pos_right _ ha.le
  have : B 0 0 * deg B p = (B 0 0*p 0+B 0 1*p 1)^2+B.det*p 1^2 := by
    simp [deg,mulVec,dotProduct,Fin.sum_univ_two,det_fin_two,hs.apply 0 1]
    ring
  rw [this]
  by_cases h : p 1 = 0
  · have : p 0 ≠ 0 := fun e => hp (funext fun i => by fin_cases i <;> assumption)
    rw [h]
    simpa using sq_pos_of_ne_zero (mul_ne_zero ha.ne' this)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))

open Filter

lemma large (B : M) :
    ∀ᶠ d in atTop, 0 < (diag₂ d+B).det ∧ 0 < (diag₂ d+B) 0 0 := by
  filter_upwards [eventually_ge_atTop (1-B 0 0),
    eventually_gt_atTop (max 0 (B 0 1*B 1 0)-B 1 1)] with d ha hb
  have h : B 0 1*B 1 0 < d+B 1 1 := by omega
  simp [diag₂, det_fin_two]
  exact ⟨h.trans_le (le_mul_of_one_le_left (by omega) (by omega)), by omega⟩

end Marker.Swell

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
