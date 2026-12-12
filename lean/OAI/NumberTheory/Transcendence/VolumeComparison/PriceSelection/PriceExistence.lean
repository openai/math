module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.FamilyPrices
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import all OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.ExactLaw


noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open PeriodBounds ExactCosts Filter MeasureTheory
open scoped EmbeddingLaw OAI.Analysis.Harmonic

/-! ## Books on hand -/

private lemma in_stock [JointSelection] [FieldComparison.CentroidCosts]
    {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (P : Prices K) {U : Ultrafilter ℕ} (hU : U.toFilter ≤ atTop) :
    Nonempty (Book P U) := by
  have fit := PD.mint_fits P U hU (fun _ : Empty => ∅) 1 zero_lt_one (fun i => i.elim)
  obtain ⟨I, -⟩ := JointSelection.pick fit zero_lt_one (μ := Measure.dirac ())
    (R := fun _ _ => True) (Eventually.frequently
      (.of_forall fun _ => ⟨⊤, trivial, fun i => i.elim⟩))
  exact ⟨I.book⟩

open NumberField InfinitePlace in
public theorem FamilyPrices.of_prerequisites [JointSelection] [FieldComparison.CentroidCosts] [RationalTests.Stock] : FamilyPrices where
  stock P _ hU := in_stock P hU
  sample := by
    let K := CyclotomicField 4 ℚ
    have : IsTotallyComplex K := by
      refine @IsCyclotomicExtension.Rat.isTotallyComplex 4 _ K _ _ ?_ (by decide)
      convert! CyclotomicField.isCyclotomicExtension 4 ℚ
    obtain ⟨P⟩ := RationalTests.Stock.available K
    obtain ⟨b⟩ := in_stock P (Ultrafilter.of_le atTop)
    obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
    exact ⟨⟨K, P, _, b, σ⟩⟩

/-! ## Tickets through selection engine internals -/

section

open ProbabilityTheory ExactSelection

private lemma cheap (I : Type) {τ : ℝ} (ht : 0 < τ) :
    loss (none : Option I) τ (printLimit I τ) + Nat.card I * printLimit I τ + 1/2 ≤ 15/16 := by
  have pos := printShare_pos I
  have low : printShare I ≤ 1 := by
    unfold printShare
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℝ) (Nat.card I))]
  have a : (Nat.card I : ℝ) * printShare I ≤ 1/8 := by
    unfold printShare
    field_simp
    linarith
  have b (x) (hx : min τ (printShare I) ≤ x) :
      Nat.card I * printLimit I τ ≤ x * (1/8) / 2 := by
    unfold printLimit
    rw [← mul_div_assoc, mul_left_comm]
    have : 0 < x := (lt_min ht pos).trans_le hx
    gcongr
  have c : loss (none : Option I) τ (printLimit I τ) ≤ 1/16 := by
    simp only [loss, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [div_le_iff₀ ht]
    linarith [b τ (min_le_left ..)]
  linarith [b 1 ((min_le_right ..).trans low)]

attribute [local instance] Press.prob

public theorem JointSelection.of_prerequisites [PeriodBounds.FlagTests.Optics] : JointSelection where
  pick {K} _ _ _ {Pkt} _ {D} {P} fit {τ} hτ {Θ} _ {μ} _ {R} h := by
    obtain ⟨g, gmono, hg⟩ := extraction_of_frequently_atTop h
    choose t ht ok using hg

    obtain ⟨p,_⟩ := press P
    have law b : D.law b = fieldLaw P b := by
      have kern : (D.sheet b).law none (D.sheet b).arch =
          FieldComparison.archKernel (P.portion _ (tick_pos b)) := Kernel.ext (fit b)
      exact congrArg ((sky K none) ⊗ₘ ·) kern
    obtain ⟨room⟩ := file_aux p D.roof (D.sheet 0).arch law
    have high : Positive D.packet := fun i => D.pos.trans_le (D.mass i)
    have := spools_prob high
    let test n b i := (t n).safe i b
    let G n b (z : Run K Pkt Θ b) :=
      ranWon D.packet μ none τ (test n) b z ∧
        ∀ i, test n b i (seats z.1 i) z.2
    obtain ⟨d, freq⟩ := lock_clip (joint_prob (μ := μ) high) room D.free G (by
      intro n
      filter_upwards [eventually_all.mpr (ok n), (room.safe (1/2) (by norm_num)).filter_mono D.free]
        with b hb guard
      have risk : Risk P D.packet μ (test n) b (printLimit Pkt τ) := by
        intro i
        rw [← law]
        exact (hb i).weaken (mul_le_mul_of_nonneg_right (D.mass i) (printLimit_pos Pkt hτ).le)
      exact (((win_hp p high none hτ risk).and (passes_hp p high risk)).and
        (guard.pull (measurePreserving_fst.comp measurePreserving_fst))).weaken (cheap Pkt hτ))
    obtain ⟨_, one⟩ := freq.exists
    obtain ⟨_, hb⟩ := one.exists
    let ink : Ink D P Θ := ⟨d.page,d.seat,hb.1.valid,d.phase⟩
    exact ⟨ink, gmono.tendsto_atTop.frequently (freq.mono fun n hn =>
      ⟨t n, ht n, fun i => hn.mono fun _ h => h.2 i,
        fun i => hn.mono fun _ h => (h.1.all rfl).mono fun _ hw => hw i⟩)⟩

end

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
