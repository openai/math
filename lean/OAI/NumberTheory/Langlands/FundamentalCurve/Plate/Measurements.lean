module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.LocalLawDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Canvas
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Model.Extension
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Limits
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.Module

/-!
# Simultaneous measurements (`fc:localu:plate`)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory _root_.Filter Topology

universe u v

open LocalLaw

variable {X : Type u} [Lattice X] [Ranked X] (S : Shifts X)
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Simultaneous measurements, with the displacement geometry. -/
public theorem simultaneous [RankCC X] (G : Geometry S)
    (F : E → X) (iso : ∀ x y, G.distance (F x) (F y) = dist x y) :
    MeasurableFlat F G := by
  let := G.metric
  have := G.cat
  let : Window X := {
    roll := S.auto
    roll_zero := S.zero
    roll_roll := fun r s x => (S.add x s r).trans (congrArg (S.move x) (add_comm s r))
    roll_mono := fun _ _ h x => S.mono (le_refl x) h
    rk_roll := fun r x => S.rk_move x r
    reach := fun x y => by
      obtain ⟨_, b, _, h⟩ := S.reach y x
      exact ⟨b, h⟩
    blend := fun t x y => interp x y t.val
    blend_self := fun t x => interp_self x _
    blend_mono := fun t _ _ _ _ => G.monotone _ _ _ _ t.val
    blend_roll := fun t a b x y => G.shift x y a b _ t.2.1.le t.2.2.le
    rk_blend := fun t x y => G.affine x y _ t.2.1.le t.2.2.le
  }
  change ∀ x y, dist (F x) (F y) = dist x y at iso
  have flat : WindowFlat F := by
    rintro x y ⟨t, h, k⟩
    apply eq_interp h.le k.le
    · rw [iso, iso, dist_eq_norm, dist_comm, dist_eq_norm]
      rw [show (1 - t) • x + t • y - x = t • (y - x) by module, norm_smul, Real.norm_of_nonneg h.le]
    · rw [iso, iso, dist_eq_norm, dist_eq_norm]
      rw [show (1 - t) • x + t • y - y = (1 - t) • (x - y) by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr k.le)]
  obtain ⟨μ, M⟩ := canvas S F (fun _ _ => rfl) flat
  exact M.extend G

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
