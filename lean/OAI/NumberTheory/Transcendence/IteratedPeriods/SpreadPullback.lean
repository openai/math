module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalBettiFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadMorphism
public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadSubquotients
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pullback of cohomology families to marked spreads

Pulling a Betti marking back along the covering space gives a comparison system.
The comparison satisfies the differential equation for the pulled back
Gauss–Manin connection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Groups Matrix
open scoped _root_.Topology Matrix.Norms.Elementwise

namespace MarkedSpread

variable (W : MarkedSpread) {ι : Type} {B : RationalPrincipalOpen ι} (f : B.R →+* W.A)

/-- The map from the universal cover to the family base. -/
def coverToBase : C(W.Cover, B.domain) := (W.spreadMorphism f).toBase.comp W.π

theorem evaluate_coverToBase (t : W.Cover) :
    B.evaluate (W.coverToBase f t) = (W.pointAt t).toRingHom.comp f :=
  (W.spreadMorphism f).evaluate_toBase _

theorem coverToBase_apply (t : W.Cover) (i : ι) :
    (W.coverToBase f t).val i = W.pointAt t (f (B.coordinate i)) :=
  rfl

theorem coverToBase_origin : W.coverToBase f W.origin = (W.spreadMorphism f).genericPoint := by
  rw [coverToBase, ContinuousMap.comp_apply, W.π_origin]
  rfl

variable [Fintype ι] (F : CohomologyFamily B)
variable {n : Type} [DecidableEq n] [Fintype n] (e : F.Frame n)

/-- The Gauss–Manin connection pulled back along the coordinate homomorphism. -/
def pullbackConnection : Matrix n n Ω[W.A⁄W.E] :=
  of fun i j =>
    ∑ a, f (F.connection e a i j) • KaehlerDifferential.D W.E W.A (f (B.coordinate a))

/-- The cohomology family compared in a marking over the universal cover. -/
def pullbackSystem (s : F.Sheet n (W.coverToBase f)) : W.System n where
  fiber t := F.realization e (s.b t)
  connection := W.pullbackConnection f F e

theorem exists_pullbackSystem {x : B.domain} (hx : (W.spreadMorphism f).genericPoint = x)
    (b : F.Mark n x) :
    ∃ s, (W.pullbackSystem f F e s).fiber W.origin = F.realization e b := by
  rw [← W.coverToBase_origin] at hx
  subst x
  obtain ⟨s, hs⟩ := F.exists_sheet (W.coverToBase f) W.origin b
  exact ⟨s, congrArg (F.realization e) hs⟩

theorem pullbackConnection_contractDifferential (γ : AnalyticDisk W.E W.A)
    (t : W.Cover) (h : W.pointAt t = γ.point 0) :
    (W.pullbackConnection f F e).map γ.contractDifferential =
      ∑ a, γ.velocity (f (B.coordinate a)) •
        (F.connection e a).map (B.evaluate (W.coverToBase f t)) := by
  ext i j
  rw [pullbackConnection, map_apply, of_apply, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smulₛₗ, γ.contractDifferential_D, Matrix.smul_apply, map_apply,
    W.evaluate_coverToBase, h]
  exact mul_comm ..

variable (s : F.Sheet n (W.coverToBase f))

theorem pullbackSystem_horizontal (v : FamilyVariation) :
    IsHorizontalOnDisks W.pointAt (fun t => ((W.pullbackSystem f F e s).fiber t).P.val)
      (W.pullbackConnection f F e) := by
  intro γ g c h i j
  have d : HasDerivAt (fun z => (W.coverToBase f (g z)).val)
      (fun a => γ.velocity (f (B.coordinate a))) 0 :=
    hasDerivAt_pi.mpr fun a => (γ.hasDerivAt_velocity _).congr_of_eventuallyEq
      (h.mono fun z hz => by simp only [W.coverToBase_apply, hz])
  rw [W.pullbackConnection_contractDifferential f F e γ (g 0) h.self_of_nhds]
  have hd := s.hasDerivAt_comparison (v F n) e c d
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j

theorem pullbackSystem_isHorizontalHodgeSystem (v : FamilyVariation)
    (cal : FamilyCalibration) : (W.pullbackSystem f F e s).IsHorizontalHodgeSystem where
  horizontal := W.pullbackSystem_horizontal f F e s v
  mhs _ := ((cal F).well n).isMHS e _

end MarkedSpread

end OAI.NumberTheory.Transcendence.IteratedPeriods
