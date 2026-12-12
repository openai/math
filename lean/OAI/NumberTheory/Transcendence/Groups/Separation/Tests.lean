module

public import OAI.NumberTheory.Transcendence.Groups.Separation.Characters
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Separation.Reynolds

/-!
# Finite trace tests for semisimple conjugacy

Over the complex numbers, finitely many ordinary characters suffice
(`exists_char_tests`). Over other fields of definition one can still
use finitely many tests with insertions (`exists_class_tests`).

For instance for an anisotropic unit circle over ℝ the real
representations give the same trace on rotations in opposite directions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set Separation

variable [Chevalley] [StructureTheory]
  {n : Type} [DecidableEq n] [Fintype n] {G : Subgroup (GL n ℂ)}
  {K : Type} [Field K] [Algebra K ℂ]

namespace ZClosed

theorem classTest_iff_ssConj (hz : ZClosed (G : Set (GL n ℂ)))
    (hG : DefinedOver K (G : Set (GL n ℂ))) (x y : G) :
    (∀ t : ClassTest K G, t.value x = t.value y) ↔ SSConj G x.val y.val := by
  refine ⟨fun h => ?_, fun hc t => t.value_eq_of_ssConj hz hc⟩
  obtain ⟨d, q, hq, hK, hker⟩ :=
    hG.exists_normal_quotient (hz.theory.radical_definedOver hG)
      hz.theory.radical_closed hz.theory.radical_normal
  have hk (g : G) : q g = 1 ↔ g.val ∈ unipotentRadical G :=
    show g ∈ q.ker ↔ g.val ∈ unipotentRadical G by rw [hker]; rfl
  have hc := hq.zClosed_range_subgroup hz
  have hr : Reductive q.range :=
    (hz.theory.reductive_range_iff q hq hc).mpr fun g => (hk g).mpr
  refine SSConj.of_range hz hq
    (fun g hg => hz.theory.radical_unipotent ((hk g).mp hg)) ?_
  exact ssConj_of_classTest_reductive hc hr (hK.definedOver_range hG)
    (x := q.rangeRestrict x) (y := q.rangeRestrict y) fun t =>
      h (t.pull q.rangeRestrict (regular_subtype_iff.mpr hq) hK)

/-- Finitely many rational traces with insertions detect semisimple
conjugacy. -/
theorem exists_class_tests (hz : ZClosed (G : Set (GL n ℂ)))
    (hG : DefinedOver K (G : Set (GL n ℂ))) :
    ∃ (d : ℕ) (f : Fin d → ClassTest K G), ∀ x y : G,
      (∀ i, (f i).value x = (f i).value y) ↔ SSConj G x.val y.val := by
  obtain ⟨d, f, hf⟩ := exists_finite_regular_tests fun t : ClassTest K G => t.regular_value
  exact ⟨d, f, fun x y => (hf x y).trans (hz.classTest_iff_ssConj hG x y)⟩

theorem sameCharacter_iff_ssConj (hz : ZClosed (G : Set (GL n ℂ))) (x y : G) :
    SameCharacter x y ↔ SSConj G x.val y.val :=
  (sameCharacter_iff_tests x y).trans (hz.classTest_iff_ssConj (definedOver_complex _) x y)

/-- Finitely many characters detect semisimple conjugacy. -/
theorem exists_char_tests (hz : ZClosed (G : Set (GL n ℂ))) :
    ∃ (ι : FI) (m : ι → FI) (ρ : ∀ i, G →* GL (m i) ℂ),
      (∀ i, Regular (ρ i)) ∧
      ∀ x y : G, (∀ i, (ρ i x).val.trace = (ρ i y).val.trace) ↔ SSConj G x.val y.val := by
  obtain ⟨ι, m, ρ, hr, hρ⟩ := exists_sameCharacter_tests G
  exact ⟨ι, m, ρ, hr, fun x y => (hρ x y).trans (hz.sameCharacter_iff_ssConj x y)⟩

end ZClosed
end OAI.NumberTheory.Transcendence.Groups
