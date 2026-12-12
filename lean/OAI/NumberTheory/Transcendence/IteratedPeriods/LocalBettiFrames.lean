module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Local comparison in transported Betti frames

A family of transported Betti frames agrees locally with an analytic patch.
The patch transfers the comparison derivative and the continuity of the
Deligne torus action to the original parameter space.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {ι n : Type} [Fintype ι] {B : RationalPrincipalOpen ι} {X : CohomologyFamily B}

section

variable {T : Type} [TopologicalSpace T] [LocallyPathConnectedSpace T]
  {u : C(T,B.domain)} (s : X.Sheet n u) (x : T)

lemma Sheet.exists_eventually_compatible_patch :
    ∃ (U : Set (ι → ℂ)) (p : X.Patch n U), ∀ᶠ y in 𝓝 x,
      ∃ h : (u y).val ∈ U, p.b ⟨(u y).val,h⟩ = s.b y := by
  obtain ⟨U, hx, p, -, e⟩ := X.exists_patch (u x) (s.b x)
  have m : {y | (u y).val ∈ U} ∈ 𝓝 x :=
    (continuous_subtype_val.comp u.continuous).continuousAt (p.isOpen.mem_nhds hx)
  refine ⟨U, p, ?_⟩
  filter_upwards [m, pathComponentIn_mem_nhds m] with y hy h
  obtain ⟨q, hq⟩ := h
  let v : Path (⟨_, hx⟩ : U) ⟨_, hy⟩ :=
    { toFun := fun t => ⟨_,hq t⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (u.continuous.comp q.continuous)).subtype_mk _
      source' := Subtype.ext (congrArg (fun z => (u z).val) q.source)
      target' := Subtype.ext (congrArg (fun z => (u z).val) q.target) }
  refine ⟨hy, ?_⟩
  rw [← p.travels (.mk v), e]
  exact s.travels (.mk q)

end

end OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily.Sheet
open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} {F : CohomologyFamily B}
variable {T : Type} [TopologicalSpace T] [LocallyPathConnectedSpace T] {u : C(T, B.domain)}
variable {n : Type} (s : F.Sheet n u)

variable [DecidableEq n] [Fintype n]

theorem continuous_comparison (v : Varies F n) (e : F.Frame n) :
    Continuous fun x => (F.comparison e (s.b x)).val := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, p, hp⟩ := s.exists_eventually_compatible_patch x
  obtain ⟨hx, _⟩ := hp.self_of_nhds
  refine (((v.frame e).analytic p _ hx).continuousAt.comp (f := fun y => (u y).val)
    u.continuous.subtype_val.continuousAt).congr ?_
  filter_upwards [hp] with y hy
  obtain ⟨h, hy⟩ := hy
  exact congrArg Units.val ((p.comparisonFamily_comparison e ⟨_, h⟩).trans (congrArg (F.comparison e) hy))

theorem continuous_hodgeAction (v : Varies F n) (t : Groups.HT) :
    Continuous fun x => F.hodgeAction (s.b x) t := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, p, hp⟩ := s.exists_eventually_compatible_patch x
  obtain ⟨hx, _⟩ := hp.self_of_nhds
  have h : Continuous (fun z : U => F.hodgeAction (p.b z) t) :=
    (v.pull p.isOpen p.sheet id (fun _ => rfl) (fun _ _ => analyticAt_id)).continuous_hod t
  classical
  let g (z : ι → ℂ) := if hz : z ∈ U then F.hodgeAction (p.b ⟨z, hz⟩) t else 1
  have hc : ContinuousOn g U := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact h.congr fun z => by simp [g, z.property]
  refine ((hc.continuousAt (p.isOpen.mem_nhds hx)).comp (f := fun y => (u y).val)
    u.continuous.subtype_val.continuousAt).congr ?_
  filter_upwards [hp] with y hy
  obtain ⟨h, hy⟩ := hy
  dsimp [g]
  rw [dite_eq_left h]
  exact congrArg (fun b => F.hodgeAction b t) hy

theorem hasDerivAt_comparison (v : Varies F n) (e : F.Frame n) {g : ℂ → T} {z : ℂ}
    (hc : ContinuousAt g z)
    {d : ι → ℂ} (hd : HasDerivAt (fun w => (u (g w)).val) d z) :
    HasDerivAt (fun w => (F.comparison e (s.b (g w))).val)
      (- ((∑ i, d i • (F.connection e i).map (B.evaluate (u (g z)))) * (F.comparison e (s.b (g z))).val)) z := by
  obtain ⟨U, p, hp⟩ := s.exists_eventually_compatible_patch (g z)
  obtain ⟨hx, he⟩ := hp.self_of_nhds
  let X : U := ⟨_, hx⟩
  have h := ((v.frame e).analytic p X hx).differentiableAt.hasFDerivAt.comp_hasDerivAt z hd
  erw [(v.frame e).isConn p X d] at h
  have ec : F.comparison e (s.b (g z)) = F.comparison e (p.b X) :=
    congrArg (F.comparison e) he.symm
  rw [ec]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually hp] with w hw
  obtain ⟨h, hw⟩ := hw
  exact congrArg Units.val ((p.comparisonFamily_comparison e ⟨_, h⟩).trans (congrArg (F.comparison e) hw)).symm

end OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily.Sheet
