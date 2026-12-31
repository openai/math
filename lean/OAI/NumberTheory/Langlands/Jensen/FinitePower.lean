module

public import OAI.NumberTheory.Langlands.Jensen.Tests
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.Jensen.Power.PowerGain
import OAI.NumberTheory.Langlands.Words
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Finite-terminal primitive criterion
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open Rack Power Filter

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {Ω : Type*} {J : JensenTest Ω} {g : Gens S Ω} {t : Finset Ω} {i : Side}

lemma FiniteTest.exists_ge (hf : FiniteTest J t) {h : Ω → ℝ} (hh : h ∈ J.h) :
    ∃ z ∈ t, h J.center ≤ h z := by
  obtain ⟨z, hz, hle⟩ := t.exists_max_image h hf.nonempty
  refine ⟨z, hz, ?_⟩
  rw [← J.harmonic hh, hf.mean h (fun x => min (h x) (h z))
    (fun x hx => (min_eq_left (hle x hx)).symm)]
  exact J.source.le_const ((J.bounded hh).inf (.const _)) (fun _ => min_le_right ..)

private def full (J : JensenTest Ω) (g : Gens S Ω) : Deck S Ω := ⟨g, J.h⟩

private lemma mem {n} {h} (hh : (full J g).Tune n h) : h ∈ J.h := by
  induction hh with
  | zero => exact J.const_mem _
  | tone h => exact h
  | add _ _ ih ik => exact J.h.add_mem ih ik

private lemma phrase {n} {x : Ω → S A} (hx : (full J g).Phrase n x) : Jensen.Word S g x := by
  induction hx with
  | letter h => exact .var h
  | mul _ _ ih ik => exact .mul ih ik

private lemma low (hf : FiniteTest J t) (hg : OrderTest J t S g i) (k : ℕ) :
    Low (full J g) i ⟨J.center, t, hf.nonempty, 0⟩ k 0 := by
  have hi : i.orient 0 = 0 := by cases i <;> simp
  constructor
  · intro n h _ hh
    simp only [Trial.loss, hi, neg_zero, shift_zero]
    refine i.gap_nonpos.mpr ?_
    cases i
    · obtain ⟨z, hz, he⟩ := hf.exists_ge (mem hh)
      exact Side.pos.trans (shift_mono_right _ he)
        (Side.pos.le_collect hf.nonempty (fun t => shift 0 (h t)) hz)
    · obtain ⟨z, hz, he⟩ := hf.exists_ge (J.h.neg_mem (mem hh))
      exact le_trans (Side.neg.le_collect hf.nonempty (fun t => shift 0 (h t)) hz)
        (shift_mono_right _ (neg_le_neg_iff.mp he))
  · intro n h _ hh B w m _ hw
    simp only [Trial.loss, hi, neg_zero, shift_zero]
    refine i.gap_nonpos.mpr (hg (phrase hw) (mem hh) _ fun _ hz => ?_)
    exact i.le_collect _ (fun t => shift (w t) (h t)) hz

private lemma gain (hc : S.Convolution) (hf : FiniteTest J t)
    (hg : OrderTest J t S g i)
    {x : Ω → S A} {k c} (hx : (full J g).Expands i x k c) :
    value i (x J.center) ≤ J.source (fun z => value i (x z)) := by
  obtain ⟨h, hh, he⟩ := hf.free (fun z => -rk (x z))
  have ht z (hz : z ∈ t) : i.orient (h z) = -value i (x z) := by
    rw [he z hz]; cases i <;> rfl
  have hh' : h ∈ (full J g).tones := hh
  let P : Trial Ω := ⟨J.center, t, hf.nonempty, 0⟩
  have hle : value i (shift (x J.center) (h J.center)) ≤ 0 := by
    refine (hx.tone hh').gain (P := P) hc (fun z hz => ?_) (fun n _ => ⟨0, by simp, ?_⟩)
    · rw [value_shift, ht z hz, add_neg_cancel]
    · simp only [Trial.repeatSlack, P, mul_zero]
      exact low hf hg _
  have ho : (fun z => i.orient (h z)) ∈ J.h := by
    cases i
    · exact hh
    · exact J.h.neg_mem hh
  rw [value_shift, ← J.harmonic ho, hf.mean _ _ ht, Mean.neg] at hle
  exact sub_nonpos.mp hle

/-- Oriented call inequality. Does not require harmonic ranks. -/
lemma OrderTest.call (hg : OrderTest J t S g i)
    (hc : S.Convolution) (hf : FiniteTest J t)
    {x : Ω → S A} (hx : In J S g x) (y : S A) :
    i.gap (x J.center) y ≤ J.source (fun z => i.gap (x z) y) := by
  obtain ⟨k, hk⟩ := eventually_pure.mp (Deck.eventually_expands hx (i := i) (l := pure (full J g))
    (d := id) (fun h => eventually_pure.mpr h) (fun h => eventually_pure.mpr h))
  simp only [gap_value, Mean.sub, Mean.const]
  exact sub_le_sub_right (gain hc hf hg (hk.bound (.const _))) _

lemma OrderTest.joint (hg : OrderTest J t S g i)
    (hc : S.Convolution) (hf : FiniteTest J t)
    (hb : ∀ {A} {x}, x ∈ g A → HasBound x)
    (hr : ∀ {A} {x}, x ∈ g A → J.source (fun z => rk (x z)) = rk (x J.center)) :
    Joint J S g where
  bounded := hb
  rank := hr
  test {A} {x} hx y := by
    cases i
    · exact hg.call hc hf hx y
    · have h (z) : gap z y = Side.neg.gap z y + (rk z - rk y) := by
        simp only [Side.neg_gap, gap, inf_comm]
        ring
      simp_rw [h]
      rw [Mean.add, Mean.sub, Mean.const, In.rank hx hr]
      exact add_le_add (hg.call hc hf hx y) le_rfl

end OAI.NumberTheory.Langlands.Jensen
