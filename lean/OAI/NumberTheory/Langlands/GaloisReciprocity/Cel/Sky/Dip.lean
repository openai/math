module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Wing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Kick
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Calm

/-! Charging selected kicks to a toll. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {e : Amp} {m : ProbabilityMeasure (Tape e K)}

private lemma tick_step (e) (i) (j : ℕ+) (z) :
    tick e (i+j) z = tick e i z + step e j := by
  unfold tick step; push_cast; ring

private lemma contact_weight (e i) (j : ℕ+) (z) :
    contact e i (i+j) z *
      (Real.exp (-tick e i z / 2) * Real.exp (-tick e (i+j) z / 2)) =
      coef e j := by
  have pos : 0 < step e j := mul_pos (Nat.cast_pos.mpr j.pos) e.pos
  rw [contact, tick_step, min_eq_left (by linarith), coef, ← Real.exp_add,
    mul_assoc, ← Real.exp_add]
  ring_nf

private lemma duet_kick (U V : Profile K) (i : ℤ) (j : ℕ+) (s) :
    duet m i (i+j) (contact e i (i+j)) (wing s U) (wing s V) =
    kick m U V i j s := by
  unfold duet kick
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [lane, wing_apply, foot, chord, pairMap, scroll, shift, add_zero]
  rw [← contact_weight e i j t.1.val,
    show tick e i t.1.val - s + step e j = tick e (i+j) t.1.val - s by rw [tick_step]; ring]
  ring

private lemma duet_reverse (f g : Profile K) (i k) :
    duet m k i (contact e k i) f g = duet m i k (contact e i k) g f := by
  unfold duet
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [contact]
  rw [min_comm, mul_right_comm]

private def pair : ℕ+ × Bool × ℕ → ℤ × ℤ
  | (j,true,i) => (i,(i : ℤ)+j)
  | (j,false,i) => ((i : ℤ)+j,i)

private lemma pair_injective : Function.Injective pair := by
  rintro ⟨j,b,i⟩ ⟨k,c,l⟩
  have := j.pos
  have := k.pos
  cases b <;> cases c <;> simp only [pair, Prod.mk.injEq, true_and,
    show j = k ↔ j.val = k.val from Subtype.ext_iff] <;> omega

lemma dance_le (m : ProbabilityMeasure (Tape e K)) (N : ℕ+) (F G : Profile K)
    (J : Finset ℕ+) (s : ℝ) :
    ∃ I, dance m N (F-G) (G-F) J s ≤ toll m I (wing s F) (wing s G) := by
  let p := (J ×ˢ (Finset.univ ×ˢ Finset.range N)).image pair
  let I := p.image Prod.fst ∪ p.image Prod.snd
  have sub : p ⊆ I ×ˢ I := fun _ h => Finset.mem_product.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
  refine ⟨I, ?_⟩
  rw [toll, sub_wing, sub_wing, choir, ← Finset.sum_product']
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => duet_nonneg))
  apply le_of_eq
  unfold p dance
  rw [Finset.sum_image pair_injective.injOn, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_product, Fintype.sum_bool]
  simp only [march, pair]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => (duet_kick ..).symm
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [duet_reverse, duet_kick]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
