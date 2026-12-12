module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffPurity
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffExternalProof
public import OAI.NumberTheory.Transcendence.MumfordTate.A.ModelKit
public import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed
public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.K.ComputeRadical
public import OAI.NumberTheory.Transcendence.Eff.GLEliminate

/-!
# Test by vanishing of the unipotent radical
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open Effective Groups Deep Measurement Codec

variable [RSys.GradeTheory.{0}] [StructureTheory]
  [AbsoluteComparison] [ComparingModels]

lemma criterion {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n)
    (hx : Geometric comparisonPP ⊥ X) :
    PurePart comparisonPP X ↔ ∀ g ∈ unipotentRadical X.group, g = 1 := by
  have := ComparingModels.geo comparisonPP
  have h := comparisonPP.realGeo
  have w : (Geometric comparisonPP ⊥).Weighted RI.hod :=
    { toTensorClosed := h.tens _
      weights := by intros; exact h.weights _ ‹_›
      reductive_pure := by intros; exact (h.polarizable _ ‹_› _ ‹_›).reductive }
  change Geometric comparisonPP ⊥ X ∧ _ ↔ _
  rw [and_iff_right hx, ← w.grade.radical_bot hx, eq_bot_iff]
  constructor
  · intro e g hg
    exact congrArg Subtype.val (show (⟨g, unipotentRadical_le _ hg⟩ : X.group) = 1 from e hg)
  · intro e g hg
    exact Subgroup.mem_bot.mpr (Subtype.ext (e _ hg))

theorem PurityTest.assemblyStep [ESATheory] [Chevalley]
    (a : GeometricAlgorithmTheorem) : PurityTest := by
  classical
  have := a.1
  have test : Can (INPUT n : EFI, ALL X : Sys ⊥ n,
      sysPeriodData (Geometric comparisonPP) ⊥ X ⟶ₑ
      getE (PurePart comparisonPP X)) := by
    eff_intro n X p
    eff_have eqs : glEquations ℚ (SetLike.coe X.group)
    · eff_apply a.2.byPeriod.answers.can ⊥ n X eff_fst eff_fst
      · eff_apply (GeneratorInput.numberField ⊥)
      · eff
      · eff
    eff_obtain hx := p
    eff_obtain ps hp := eqs
    eff_have : esa (· ∈ X.group)
    · change _ ∧ ∀ g, g ∈ X.group ↔ _ at hp
      simp only [hp.2]
      esa_eff
    eff_have := can_unipotentRadical n _ X.zClosed_group
    · eff
    · eff
    rw [criterion X hx]
    eff_apply esa.decide
    esa_eff
  refine ⟨test, ?_⟩
  apply algorithm
  eff_intro x _
  eff_obtain r := (External.parse comparisonPP a.2) x
  · eff
  eff_have := test (.of x.n) x.X
  · eff
  · eff
  eff_apply encode (getE (decide (PurePart comparisonPP x.X))) <;> eff

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
