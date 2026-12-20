/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLStable
public import OAI.NumberTheory.RankCircuits.Lens.HWarm
public import OAI.NumberTheory.RankCircuits.Lens.StableScalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {z : Station} {s : Slot} {p : HPrime} {θ : ℝˢ}
variable {X : z.C.Obj} {Y : z.H.Obj}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X} {R : X.Sub → Y.Sub}
variable {E : RadialView Y} {f : ℕˢ → Y ⟶ₕ Y}

namespace VLModel
attribute [local trop_trigger hintCast] hintCast_hnatCast
variable {g : Scale} {d : z.G.R} {U V : X.Sub} {i : ℕˢ}
variable (h : VLModel z s p θ P v R E f)
include h

/-- Lower fee, localized on a prefix. -/
theorem fee_prefix (m : z.d.Mod (z.fare p i))
    {x : ℝˢ} (ax : s.a ≤ x) (xb : x ≤ s.b)
    (u : U ≤ (P x).range) :
    ((z.G.res (z.fare p i) - z.G.res θ) * z.G.res x⁻¹) * U.dim ≤
      (R U).leak (f i).range := by
  have t := h.leak_sup_eq ((h.window m).lower ax xb) u
  apply le_trans _ (le_trans t.ge (Obj.Sub.leak_anti_right _ le_sup_left))
  rw [h.leak]
  apply mul_le_mul_of_nonneg_right (le_min (le_max_left ..) _) U.dim_nonneg
  rtrop

/-- Universal fee, through the station WC height precision. -/
theorem fee (m : z.d.Mod (z.fare p i)) (um : z.h.Mod U.dim.val) :
    ((z.G.res (z.fare p i) - z.G.res θ) * P.hl' s U).val ≤ₐ[z.h.v]
      ((R U).leak (f i).range).val ∧
    ((R U).leak (f i).range).val ≤ₐ[z.h.v]
      ((z.G.res (z.fare p i) + z.G.res θ) * P.hl s U).val := by
  have l := h.fee_lower m U
  have r := h.fee_upper m U
  refine ⟨?_,AlmostLE.of_le r⟩
  clear r
  rw [h.cold.hlR_eq,mul_sub] at l
  rtrop

theorem fee_sharp (gd : g ≤ z.d) (sr : g.Mod s.a⁻¹)
    (tm : g.Mod θ) (m : g.Mod (z.fare p i)) (um : g.Mod U.dim.val)
    (e : (v (z.powMat p i)).image U ⊆ₐ[g] U) :
    (z.G.res (z.fare p i) * P.hl' s U).val ≤ₐ[g.v] ((R U).leak (f i).range).val ∧
    ((R U).leak (f i).range).val ≤ₐ[g.v] (z.G.res (z.fare p i) * P.hl s U).val := by
  simpa only [one_mul] using h.fee_sharp_scaled (d:=1) gd zero_le_one
    (by rtrop only [sr, gd]) tm m um e

/-- VL formula for stable subspaces. -/
theorem fee_stable (gd : g ≤ z.d) (sm : s.Mod g)
    (tm : g.Mod θ) (m : g.Mod (z.fare p i)) (um : g.Mod U.dim.val)
    (u : StableFor z P v g U) :
    ((R U).leak (f i).range).val =ₐ[g.v] (z.G.res (z.fare p i) * P.hl s U).val := by
  have warm : s.Warm g z.G := by trop only [gd, sm]
  have e := u.split.hl'_eq h.cold warm
  have t := h.fee_sharp gd sm.2.1 tm m um (u.scalar.pow m)
  have mm : g.Mod (z.G.res (z.fare p i)).val := by rtrop only [m, gd]
  exact t.2.antisymm ((e.symm.mul_left mm).le.trans t.1)

end VLModel
end OAI.NumberTheory.RankCircuits.Square
