module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixPrinciple
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Rebase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Slice

/-!
# Maxwell stability in both flavors

Adapting OAI.NumberTheory.Transcendence.Schanuel.Pad.Maxwell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

section

variable {R : Type} [RCLike R] (m : Mixer R ι)

section

variable [TensorFacts] [ActionFacts]

lemma closed : IsClosed {x : StateSpace A t ι | Still m x} := by
  classical
  let := Fintype.ofFinite ι
  rw [isClosed_iff_frequently]
  intro x hx κ _ _ g h
  have p : Continuous (power κ : StateSpace A t ι → _) :=
    continuous_pile.comp (continuous_pi fun _ => continuous_id)
  exact isClosed_iff_frequently.mp
    (isClosed_eq ((isometry_act (m.good h)).continuous.comp p) p) x
    (hx.mono fun _ hy => hy g h)

lemma convex : Geoconvex {x : StateSpace A t ι | Still m x} := by
  classical
  let := Fintype.ofFinite ι
  intro x hx y hy s κ _ _ g h
  have e : (chord x y s).power κ = chord (x.power κ) (y.power κ) s :=
    (chord_pile _ _ _).symm
  rw [e, (isometry_act (m.good h)).map_chord, hx g h, hy g h]

lemma wc : WClosed {x : StateSpace A t ι | Still m x} := by
  classical
  let := Fintype.ofFinite ι
  intro f hf κ _ _ g h
  let p : C(Circle, StateSpace A t (κ × ι)) :=
    ⟨fun z => (f z).power κ, continuous_pile.comp (continuous_pi fun _ => f.continuous)⟩
  rw [power, ← wCenter_pile (fun _ => f) p (fun _ => rfl)]
  exact (wMap_act (m.good h)).map _ _ (fun z => hf z g h)

end

variable {x y : StateSpace A t ι}

lemma scaled [DialFacts] (hx : Still m x) (s : ℝ) : Still m (x.dial s) := by
  classical
  let := Fintype.ofFinite ι
  intro κ _ _ g h
  rw [power, ← dial_pile s (fun _ => x), act_dial (m.good h)]
  exact congrArg _ (hx g h)

lemma rebased [RebaseLaw] (hx : Still m x) {t' : Therm} (e : t.width = t'.width) :
    Still m (x.rebase t') := by
  classical
  let := Fintype.ofFinite ι
  intro κ _ _ g h
  rw [power, ← rebase_pile e (fun _ => x), ← rebase_act e (m.good h)]
  exact congrArg _ (hx g h)

lemma low [ComparatorLaw] (hx : Still m x) (hy : Still m y) : Still m (x.lowOut y) := by
  classical
  let := Fintype.ofFinite ι
  intro κ _ _ g h
  rw [power, ← lowOut_pile (fun _ => x) (fun _ => y), ← lowOut_act (m.good h)]
  exact congrArg₂ _ (hx g h) (hy g h)

lemma cutLow [SliceLaw] (hx : Still m x) (s : t.Span) : Still m (x.sliceLow s) := by
  classical
  let := Fintype.ofFinite ι
  intro κ _ _ g h
  rw [power, ← sliceLow_pile s (fun _ => x), ← sliceLow_act s (m.good h)]
  exact congrArg _ (hx g h)

lemma high [ComparatorLaw] (hx : Still m x) (hy : Still m y) : Still m (x.highOut y) := by
  classical
  let := Fintype.ofFinite ι
  intro κ _ _ g h
  rw [power, ← highOut_pile (fun _ => x) (fun _ => y), ← highOut_act (m.good h)]
  exact congrArg₂ _ (hx g h) (hy g h)

lemma cutHigh [SliceLaw] (hx : Still m x) (s : t.Span) : Still m (x.sliceHigh s) := by
  classical
  let := Fintype.ofFinite ι
  intro κ _ _ g h
  rw [power, ← sliceHigh_pile s (fun _ => x), ← sliceHigh_act s (m.good h)]
  exact congrArg _ (hx g h)

end
end Rotor

open Rotor

theorem RMaxwellLaw.of_prerequisites [TensorFacts] [ActionFacts] [DialFacts]
    [RebaseLaw] [ComparatorLaw] [SliceLaw] : RMaxwellLaw where
  isClosed_RMaxwell := closed (realm _)
  geoconvex_RMaxwell := by
    intro _ _ _ _ _ _ _
    exact Rotor.convex (realm _)
  wClosed_RMaxwell := wc (realm _)
  RMaxwell_dial := scaled (realm _)
  RMaxwell_rebase := rebased (realm _)
  RMaxwell_lowOut := low (realm _)
  RMaxwell_highOut := high (realm _)
  RMaxwell_normalizedLow := fun hx hy => scaled _ (low (realm _) hx hy) _
  RMaxwell_normalizedHigh := fun hx hy => scaled _ (high (realm _) hx hy) _
  RMaxwell_sliceLow := cutLow (realm _)
  RMaxwell_sliceHigh := cutHigh (realm _)

theorem MaxwellLaw.of_prerequisites [TensorFacts] [ActionFacts] [DialFacts]
    [RebaseLaw] [ComparatorLaw] [SliceLaw] : MaxwellLaw where
  isClosed_Maxwell := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact closed (dream _)
  geoconvex_Maxwell := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact Rotor.convex (dream _)
  wClosed_Maxwell := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact wc (dream _)
  Maxwell_dial := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx => scaled _ hx
  Maxwell_rebase := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx => rebased _ hx
  Maxwell_lowOut := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx => low _ hx
  Maxwell_highOut := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx => high _ hx
  Maxwell_normalizedLow := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx hy => scaled _ (low _ hx hy) _
  Maxwell_normalizedHigh := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx hy => scaled _ (high _ hx hy) _
  Maxwell_sliceLow := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx => cutLow _ hx
  Maxwell_sliceHigh := by
    intro _ _ _ _ _ _ _
    simp only [mx]
    exact fun hx => cutHigh _ hx

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
