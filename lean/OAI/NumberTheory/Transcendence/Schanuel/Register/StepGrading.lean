module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.GradeLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull

/-!
# Bit grades at and around steps

The step on a register is cold on low bits and hot on high bits.
Using the step strip calculation we deduce both grades.
In the ambient band, for registers comparable to the step one grade determines the full register (split).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

variable {ι α : Type}

lemma ComplexDigits.place_eq_high {a b n} (e : n = a+b) (x : ComplexDigits b α) :
    place a n x = high (by omega) x :=
  funext fun _ => Prod.ext (Bits.place_eq_high e _) (Bits.place_eq_high e _)

lemma ComplexDigits.cut_high {a b n} (e : n = a+b) (x : ComplexDigits b α) :
    cut a b (high (by omega) x : ComplexDigits n α) = x := by
  rw [← place_eq_high e, cut_place e.ge]

namespace Register

open Growth.LimitState Filter

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} [Finite α]
variable {n m a b : ι → ℕ}

omit [StateSpace.Facts] in
lemma qIso_bitsChart (M : DigitScale ι) (α : Type) [Finite α] (e : n = a+b) :
    M.QuasiAdditiveEquiv (bitsChart α e) :=
  M.qiso_chart _ _ _ (congrFun e) α

lemma lowBits_step (h : m ≤ n) (s : ι → ℕ) :
    lowBits m (step M.toScaledFamily n α s) = step _ _ _ s := by
  rw [← strip_zero h (band_step ..).upper, strip_const_step, show s - 0 = s by ext; simp]
  exact .of_forall fun i => by simpa using h i

lemma strip_tail_le_highBits (e : n = a+b) (x : Register M.toScaledFamily n α) :
    strip (fun _ => a) b x ≤ highBits b x :=
  le_of_map_id (((map_strip ..).comp (map_high (by rw [e]; exact le_add_self) x)).congr
    (fun i => ComplexDigits.cut_high (congrFun e i)))

lemma highBits_step (h : m ≤ n) (s : ι → ℕ) :
    highBits m (step M.toScaledFamily n α s) = step _ _ _ (s - (n - m)) := by
  have e := eq_sub_add_bits h
  apply le_antisymm
  · exact (highBits_le h).mpr ((map_steps_place ..).congr (fun i => ComplexDigits.place_eq_high (congrFun e i)))
  · simpa only [strip_const_step _ _ _ _ _ _ (.of_forall (congrFun e · |>.ge))] using
      strip_tail_le_highBits e (step M.toScaledFamily n α s)

variable {x : Register M.toScaledFamily n α}

lemma lowBits_below (h : a ≤ n) (hx : x.Band 0 1) (h' : x ≤ step _ _ _ a) :
    lowBits a x = anchor _ _ 0 :=
  le_antisymm ((lowBits_mono h h').trans_eq ((lowBits_step h _).trans (step_full ..)))
    (hx.lowBits h).lower

lemma highBits_above (e : n = a+b) (hx : x.Band 0 1) (h' : step _ _ _ a ≤ x) :
    highBits b x = anchor _ _ 1 := by
  have h : b ≤ n := by rw [e]; exact le_add_self
  refine le_antisymm (hx.highBits h).upper (le_trans ?_ (highBits_mono h h'))
  rw [highBits_step h,show a - (n-b) = 0 by rw [e]; ext; simp,step_zero]

lemma split_below (e : n = a+b) (hx : x.Band 0 1) (h : x ≤ step _ _ _ a) :
    relabel (bitsChart α e) x = pack (anchor _ _ 0) (highBits b x) := by
  have q := qIso_bitsChart M α e
  refine eq_of_length_le ((relabel_le q).mpr ?_) ?_
  · rw [map_from_pack q.symm.quasi]
    exact ⟨(le_step.mp h).1.congr (fun _ _ => (ComplexDigits.chart_symm_low_place ..).symm),
      (map_high (by rw [e]; exact le_add_self) x).congr (fun _ _ => (ComplexDigits.chart_incl ..).symm)⟩
  · rw [length_pack,length_relabel q,
      ← lowBits_below (by rw [e]; exact le_self_add) hx h,length_bits e]

lemma split_above (e : n = a+b) (hx : x.Band 0 1) (h : step _ _ _ a ≤ x) :
    relabel (bitsChart α e) x = pack (lowBits a x) (anchor _ _ 1) := by
  refine relabel_eq_of_length (qIso_bitsChart M α e) ?_ ?_
  · have : b = n-a := by rw [e]; ext; simp
    subst b
    rw [map_to_pack]
    exact ⟨map_low (by exact le_self_add.trans e.ge) x, (step_le.mp h).2⟩
  · rw [length_pack, ← highBits_above e hx h,length_bits e]

lemma strip_tail_below (e : n = a+b) (hx : x.Band 0 1) (h : x ≤ step _ _ _ a) :
    strip (fun _ => a) b x = highBits b x := by
  apply le_antisymm (strip_tail_le_highBits e _)
  refine le_strip.mpr ⟨?_, (hx.highBits (by rw [e]; exact le_add_self)).upper⟩
  have hm := map_relabel (qIso_bitsChart M α e) x
  rw [split_below e hx h, map_to_pack] at hm
  exact hm.2

end Register
end OAI.NumberTheory.Transcendence.Schanuel
