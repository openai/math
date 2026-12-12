module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.HodgeNumbers
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Swaying rails

Horizontality toolkit. Via `Motion` and `Portal`.
Cf. the variation arguments in IteratedPeriods for earlier Hodge-number rigidity.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem.Horizontal

open Filter _root_.Topology Groups SchwarzBounds

variable {p : ℕ} [Fact p.Prime] {H : Hall}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m}

lemma motion {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (h : X.Horizontal) {g : E → H.Mark} {x} (hg : Glass g x) :
    Motion (X.fiber ∘ g) x where
  wt := .of_forall fun _ => X.weight _ _
  horizontal := h _ _ hg.cont hg.hol

lemma sum (h : X.Horizontal) (h' : Y.Horizontal) : (X.sum Y).Horizontal := by
  intro E _ _ _ g x hc ha
  have a : Glass g x := ⟨hc,ha⟩
  exact ((h.motion a).sum (h'.motion a)).horizontal

lemma tensor (h : X.Horizontal) (h' : Y.Horizontal) : (X.tensor Y).Horizontal := by
  intro E _ _ _ g x hc ha
  have a : Glass g x := ⟨hc,ha⟩
  exact ((h.motion a).tens (h'.motion a)).horizontal

lemma dual (h : X.Horizontal) : X.dual.Horizontal := by
  intro E _ _ _ g x hc ha
  exact (h.motion (g:=g) ⟨hc,ha⟩).dual.horizontal

lemma mono (h : Y.Horizontal) {f : X.Map Y} (hf : f.Mono) :
    X.Horizontal := by
  intro E _ _ _ g x hc ha
  apply Motion.horizontal (X := X.fiber ∘ g)
  exact (h.motion (g:=g) ⟨hc,ha⟩).sub (.of_forall fun _ => f.morph _) (hf.map _)

lemma epi (h : X.Horizontal) {f : X.Map Y} (hf : f.Epi) :
    Y.Horizontal := by
  intro E _ _ _ g x hc ha
  apply Motion.horizontal (X := Y.fiber ∘ g)
  exact (h.motion (g:=g) ⟨hc,ha⟩).quotient (.of_forall fun _ => f.morph _) (hf.map _)

variable (p H n) in
lemma powers (i : ℤ) : (HodgeSystem.powers p H n i).Horizontal := by
  intro E _ _ _ g x hc ha
  constructor
  · exact fun _ => .of_forall fun _ => le_rfl
  · intro q v hv
    refine ⟨fun _ => v, ⟨analyticAt_const, .of_forall fun _ => hv⟩, rfl, fun _ => ?_⟩
    rw [fderiv_const_apply]
    exact Submodule.zero_mem _

lemma hodgeConvergence (h : X.Horizontal) (s : H.Mark) :
    HodgeConvergence (𝓝 s) X.fiber (X.fiber s) := by
  obtain ⟨_, t, g, hp, e⟩ := exists_portal s
  have m := (h.motion hp.glass).hodgeConvergence.along ((continuous_view t).tendsto s)
  rw [Function.comp_apply, e] at m
  refine m.congr ?_
  exact (e ▸ hp.target : ∀ᶠ u in 𝓝 s, g (view t u) = u).mono fun u hu => congrArg X.fiber hu

lemma continuous_action (h : X.Horizontal) (z : HT) :
    Continuous (fun s => (X.fiber s).action z) :=
  continuous_iff_continuousAt.mpr fun s => (h.hodgeConvergence s).action z

open Module

lemma numbers (h : X.Horizontal) (x y : H.Mark) (q : ℤ × ℤ → Prop) :
    finrank ℂ (DirectSum.part (X.fiber x).piece q) = finrank ℂ (DirectSum.part (X.fiber y).piece q) :=
  ((IsLocallyConstant.iff_eventually_eq
    (fun s => finrank ℂ (DirectSum.part (X.fiber s).piece q))).mpr fun s =>
    (h.hodgeConvergence s).numbers.mono fun _ a => a q).apply_eq_of_preconnectedSpace x y

lemma rank_F (h : X.Horizontal) (x y : H.Mark) (q : ℤ) :
    finrank ℂ ((X.fiber x).F q) = finrank ℂ ((X.fiber y).F q) := by
  rw [MHS.F_eq, MHS.F_eq]
  exact h.numbers x y _

lemma sq (h : Y.Horizontal) (s : X.SQ Y) : X.Horizontal := by
  obtain ⟨_,_,_,_,ha,hb⟩ := s
  exact (h.mono ha).epi hb

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem.Horizontal
