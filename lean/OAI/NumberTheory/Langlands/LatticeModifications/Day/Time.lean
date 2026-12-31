module
public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Faint
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring

/-!
# Combining day laws

A common parameter for deployments and filter for the top-level
Era claims. With fixed `DayKit`, the convention is a statement
“eventually at daytime”; use this to combine finitary requirements.
See `Day.arrive` in `Closure` for elimination.

Suggested use in closure files only.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter Wall
open scoped AG.Concrete Concrete
variable [DayKit]

/-- Assembly environment; use with `Day.daytime`. -/
structure Day where
  F : Type
  [field : Field F]
  [number : NumberField F]
  S : FieldSetup F
  W : Palace S
  [ex : W.Excellent]
  hd : 0 < S.clock.totalDim
  r : Reservoir
  d : Daylight S

namespace Day

attribute [instance] field number ex

noncomputable abbrev c (t : Day) := t.r.citrus

/-- Filter of deployments: a.e. reservoir, each excellent palace, sufficiently low daylight.
Used to compose Era law existence statements without coherence issues. -/
noncomputable def daytime : Filter Day where
  sets := { A | ∀ᶠ r in Reservoir.wellspring.full,
    ∀ (F : Type) [Field F] [NumberField F] (S : FieldSetup F)
      (W : Palace S) [W.Excellent] (hd : 0 < S.clock.totalDim),
    ∀ᶠ d in atBot, (⟨F, S, W, hd, r, d⟩ : Day) ∈ A }
  univ_sets := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ _ _ _ _ _ _ _ => Eventually.of_forall fun _ => Set.mem_univ _
  sets_of_superset h le := by
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact h.mono fun _ hr F _ _ S W _ hd =>
      (hr F S W hd).mono fun _ ha => le ha
  inter_sets h g := by
    simp only [Set.mem_ofPred_eq] at h g ⊢
    apply (h.and g).mono
    intro _ hr F _ _ S W _ hd
    exact ((hr.1 F S W hd).and (hr.2 F S W hd)).mono fun _ h => ⟨h.1, h.2⟩

theorem eventually_iff {P : Day → Prop} :
    (∀ᶠ t in Day.daytime, P t) ↔
      ∀ᶠ r in Reservoir.wellspring.full,
        ∀ (F : Type) [Field F] [NumberField F] (S : FieldSetup F)
          (W : Palace S) [W.Excellent] (hd : 0 < S.clock.totalDim),
        ∀ᶠ d in atBot, P ⟨F, S, W, hd, r, d⟩ :=
  Iff.rfl

theorem eventually_r {P : Reservoir → Prop}
    (h : ∀ᶠ r in Reservoir.wellspring.full, P r) :
    ∀ᶠ t in Day.daytime, P t.r :=
  eventually_iff.mpr <| h.mono fun _ h _ _ _ _ _ _ _ => Eventually.of_forall fun _ => h

end Day
end OAI.NumberTheory.Langlands.LatticeModifications
