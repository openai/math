module

public import OAI.Yamabe.Manifolds.FramedBundle.BoundaryTrace

namespace OAI

/-!
# Helpers for jets

If on the collar a physical field agrees with a (fixed) linear function of
the tubular representative of a Sobolev section, then its jets are read off
from that section's framed-bundle jets. This uses regularity in the collar,
not pointwise existence of all the normal derivatives.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Jet Filter Function

variable {m i : ℕ} [HighOrder m]
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem level_pos : 0 < m := by have := high_order m; omega

theorem eval_of_coef {s : Side} {f : TorusCylinder → E} (hf : SobolevGerm m s f)
    {a : Trace m E} (ha : a.coef = coeff s f 0) :
    a.eval = fun y => f (0, y) := by
  rw [Modes.eval, ha]
  exact funext hf.synthesize_coeff_zero

theorem eval_map_of_coef {s : Side} {f : TorusCylinder → E} (hf : SobolevGerm m s f)
    {a : Trace m E} (ha : a.coef = coeff s f 0) (L : E →L[ℝ] F) :
    (Modes.map L a).eval = fun y => L (f (0,y)) := by
  apply eval_of_coef (hf.clm L)
  rw [Modes.coef_map, ha, hf.coeff_clm L level_pos]

local notation "T" => UnitAddTorus (Fin 3)

sobDomain X
variable [CompactSpace X] {P : FramedVectorBundle X T E} {t : Tube X T}
variable (ht : t.Regular) (hP : P.Compatible t)
include ht hP

theorem surjective_jets :
    Surjective (fun x => fun i : Fin m => P.normalJet t m i x) := by
  intro z
  obtain ⟨u, hu⟩ := FramedBundle.exists_jets (m := m) ht hP
    (fun i => if h : i < m then z ⟨i,h⟩ else 0)
  exact ⟨u, funext fun i => (hu i i.2).trans (dite_eq_left i.2)⟩

omit [FiniteDimensional ℝ F] in
theorem surjective_mapped_jets {A : Type} {u : A → P.bundle.SobolevSections m}
    (hu : Surjective u) (e : E ≃L[ℝ] F)
    {j : A → (i : Fin m) → Trace (m-i) F}
    (hj : ∀ x (i : Fin m), j x i = Modes.mapEquiv e (P.normalJet t m i (u x))) :
    Surjective j := by
  intro z
  obtain ⟨v, hv⟩ := surjective_jets (m := m) ht hP fun i => (Modes.mapEquiv e).symm (z i)
  obtain ⟨x, rfl⟩ := hu v
  refine ⟨x, funext fun i => ?_⟩
  have h : P.normalJet t m i (u x) = (Modes.mapEquiv e).symm (z i) := congrFun hv i
  rw [hj, h, ContinuousLinearEquiv.apply_symm_apply]

variable (u : P.bundle.SobolevSections m) (e : E ≃L[ℝ] F)
variable {f : TorusCylinder → F} (hf : f =ᶠ[nb t.side] e ∘ P.inTubeFrame t u)
include hf

theorem regGerm_of_rep : SobolevGerm m t.side f :=
  ((FramedBundle.regGerm ht hP u).clm e.toContinuousLinearMap).congr hf

theorem coef_of_rep (hi : i < m) :
    (Modes.mapEquiv e (P.normalJet t m i u)).coef = coeff t.side f i := by
  rw [Modes.mapEquiv_apply, Modes.coef_map, FramedBundle.coef_normalJet ht hP hi, coeff_congr hf]
  exact ((FramedBundle.regGerm ht hP u).coeff_clm e.toContinuousLinearMap hi).symm

end Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus

end

end

end OAI
