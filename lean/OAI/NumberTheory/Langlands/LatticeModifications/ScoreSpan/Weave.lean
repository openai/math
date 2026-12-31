module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Actions

/-!
# Weaving span couplings on physical labels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable [Subsingleton (Eval C)]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

open Lab

variable {K : LabelKit} (D : KitRep K (FB C))
variable {ι : Type*} {A : ι → Lab K} {L : Lab K}
variable {P : Type*}

/-- Couple all the tests on one object, by the same span. -/
def Couple (J : TFun N (FB C)) {X : FB C} (r q : ℝ) (x y : P → Cut X) : Prop :=
  ∃ B : Span X, B.Rates J r ∧ ∀ p, B.Fits q (x p) (y p)

lemma couple_weave [Fintype ι] (g : Parts L A)
    (r : ι → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (x y : P → ∀ i, Cut (D.wire (A i)))
    (h : ∀ i, Couple J (r i) q (fun p => x p i) (fun p => y p i)) :
    Couple J (∏ i, r i) (q ^ Fintype.card ι)
      (fun p => D.fiber.sub.weave g (x p))
      (fun p => D.fiber.sub.weave g (y p)) := by
  suffices ∀ s M f (w : Weaver.Plan A s M f),
      Couple J (∏ i ∈ s, r i) (q ^ s.card)
        (fun p => D.fiber.sub.run (x p) w)
        (fun p => D.fiber.sub.run (y p) w) from
    this _ _ _ (Weaver.plan g)
  intro s M f w
  induction w with
  | nil =>
    simp only [Weaver.run, Finset.prod_empty, Finset.card_empty, pow_zero]
    exact ⟨_, Span.rates_one _, fun _ => Span.fits_one _⟩
  | @cons s M _ i _ _ ih =>
    obtain ⟨_, a, b⟩ := h i
    obtain ⟨_, c, d⟩ := ih
    simp only [Weaver.run, KitRep.sub_mul, KitRep.fiber_tensIso,
      Finset.prod_cons, Finset.card_cons, pow_succ']
    exact ⟨_, (a.tensor c).via (D.tensIso ..), fun p =>
      ((b p).tensor (d p) (pow_nonneg hq _)).via _⟩
  | via e _ ih =>
    obtain ⟨_, a, b⟩ := ih
    simp only [Weaver.run, KitRep.sub_act, KitRep.fiber_gate]
    exact ⟨_, a.via (D.gate e), fun p => (b p).via _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
