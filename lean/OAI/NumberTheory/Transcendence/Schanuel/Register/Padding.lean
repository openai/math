module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.StepGrading
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Radius

/-!
# Padding lemmas for arrows

Extend at the high end by hot bits, at the low end by cold bits.
If the bit radius needed for the matrix is available there,
padding preserves and reflects arrows. (The correspondence uses
mostly elementary properties of steps and of splicing two registers.)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

variable [StateSpace.Facts]

namespace Register

variable {n a b : ι → ℕ} [Finite α]

/-- Splice low and high digit bands. -/
def splice {B : ScaledFamily ι} (e : n = a+b) (x : Register B a α) (u : Register B b α) : Register B n α :=
  relabel (fun i => (bitsChart α e i).symm) (pack x u)

variable [DigitScale.Facts] {M : DigitScale ι}

section
variable (e : n = a+b)
variable {x x' : Register M.toScaledFamily a α} {u u' : Register M.toScaledFamily b α}

lemma band_splice {l r} (hx : Band l r x) (hu : Band l r u) :
    Band l r (splice e x u) :=
  (hx.pack hu).relabel (qIso_bitsChart M α e).symm

lemma relabel_splice (x : Register M.toScaledFamily a α) (u : Register M.toScaledFamily b α) :
    relabel (bitsChart α e) (splice e x u) = pack x u :=
  relabel_symm_cancel (qIso_bitsChart M α e).symm _

lemma splice_mono (hx : x ≤ x') (hu : u ≤ u') :
    splice e x u ≤ splice e x' u' :=
  relabel_mono (qIso_bitsChart M α e).symm (pack_mono hx hu)

lemma eq_splice_high {z : Register M.toScaledFamily n α} (hz : Band 0 1 z)
    (h : z ≤ step M.toScaledFamily n α a) :
    z = splice e (anchor _ _ 0) (highBits b z) := by
  rw [splice, ← split_below e hz h, relabel_symm_cancel (qIso_bitsChart M α e)]

lemma eq_splice_low {z : Register M.toScaledFamily n α} (hz : Band 0 1 z)
    (h : step M.toScaledFamily n α a ≤ z) :
    z = splice e (lowBits a z) (anchor _ _ 1) := by
  rw [splice, ← split_above e hz h, relabel_symm_cancel (qIso_bitsChart M α e)]

lemma splice_high_step (s : ι → ℕ) :
    splice e (anchor _ _ 0) (step M.toScaledFamily b α s) =
      step M.toScaledFamily n α (a+s) := by
  have h : step M.toScaledFamily n α (a+s) ≤ step M.toScaledFamily n α a :=
    step_anti _ _ _ (.of_forall fun _ => Nat.le_add_right ..)
  nth_rw 1 [eq_splice_high e (band_step ..) h]
  rw [highBits_step (by rw [e]; exact le_add_self)]
  rw [show a + s - (n - b) = s by rw [e]; ext; simp]

lemma splice_low_step {s} (h : ∀ᶠ i in M.U, s i ≤ a i) :
    splice e (step M.toScaledFamily a α s) (anchor _ _ 1) = step M.toScaledFamily n α s := by
  conv_rhs => rw [eq_splice_low e (band_step ..) (step_anti _ _ _ h)]
  rw [lowBits_step (by rw [e]; exact le_self_add)]

variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]
variable {z : LimitState M.toScaledFamily Z}

lemma map_from_splice {f : ∀ i, ComplexDigits (n i) α → Z i} (qf : M.QuasiAdditive f) :
    Map f (splice e x u) z ↔
      Map (fun i w => f i (ComplexDigits.place 0 (n i) w)) x z ∧
      Map (fun i w => f i (ComplexDigits.place (a i) (n i) w)) u z := by
  have ch := (qIso_bitsChart M α e).symm
  rw [splice, map_from_relabel ch, map_from_pack (qf.comp ch.quasi)]
  simp only [bitsChart, ComplexDigits.chart_symm_low_place, ComplexDigits.chart_incl,
    ComplexDigits.place_eq_high (congrFun e _)]

lemma map_to_splice {f : ∀ i, Z i → ComplexDigits (n i) α} :
    Map f z (splice e x u) ↔
      Map (fun i w => ComplexDigits.cut 0 (a i) (f i w)) z x ∧
      Map (fun i w => ComplexDigits.cut (a i) (b i) (f i w)) z u := by
  have ha : a ≤ n := by rw [e]; exact le_self_add
  rw [splice, map_to_relabel (qIso_bitsChart M α e).symm, map_to_pack]
  simp only [ComplexDigits.cut_zero_eq_low (ha _)]
  rfl

end

variable [Finite β] (e : n = a+b)
variable {g : Matrix β α (UltraGerm M.U ℂ)}

lemma arrow_splice_high {x : Register M.toScaledFamily b α} {y : Register M.toScaledFamily b β}
    (hy : anchor _ _ 0 ≤ y) {s}
    (hs : x ≤ step M.toScaledFamily b α s) (hg : M.Reach s g) :
    Arrow g (splice e (anchor _ _ 0) x) (splice e (anchor _ _ 0) y) ↔ Arrow g x y := by
  have hstep : Arrow g (step M.toScaledFamily n α (a+s)) (step M.toScaledFamily n β a) :=
    hg.arrow_step n (.of_forall fun _ => le_rfl)
  rw [Arrow, map_from_splice e (M.quasi_q ..), and_iff_right _]
  · rw [map_to_splice, and_iff_right _]
    · simp_rw [q_cut_place _ _ (congrFun e _).ge]
      rfl
    · exact map_of_bounds ((M.quasi_cut n 0 a α).comp
        ((M.quasi_q n g).comp (M.quasi_place b a n β))) hy le_rfl
  · rw [← splice_high_step e] at hstep
    exact ((hstep.weaken (splice_mono e le_rfl hs) le_rfl).map.comp (map_step_place ..))

lemma arrow_splice_low {x : Register M.toScaledFamily a α} {y : Register M.toScaledFamily a β}
    (hx : x ≤ anchor _ _ 1) {s} (hs : step M.toScaledFamily a β s ≤ y)
    (h : ∀ᶠ i in M.U, s i ≤ a i) (hg : M.Reach (a-s) g) :
    Arrow g (splice e x (anchor _ _ 1)) (splice e y (anchor _ _ 1)) ↔ Arrow g x y := by
  have hstep : Arrow g (step M.toScaledFamily n α a) (step M.toScaledFamily n β s) :=
    hg.arrow_step n (h.mono fun _ hi => (Nat.add_sub_of_le hi).le)
  rw [Arrow, map_to_splice, and_iff_left _]
  · rw [map_from_splice e ((M.quasi_cut n (fun _ => 0) a α).comp (M.quasi_q ..)), and_iff_left _]
    · have hl (i) : 0 + a i ≤ n i := by simp [e]
      simp_rw [q_cut_place _ _ (hl _)]
      rfl
    · exact map_of_bounds (((M.quasi_cut n 0 a α).comp (M.quasi_q ..)).comp
        (M.quasi_place b a n β)) le_rfl hx
  · rw [← splice_low_step e h] at hstep
    have hm : Map (fun i => ComplexDigits.cut (a i) (b i)) (step M.toScaledFamily n α a) (anchor _ _ 1) := by
      rw [show b = n-a by rw [e]; ext; simp]
      exact map_step_cut ..
    exact hm.comp (hstep.weaken le_rfl (splice_mono e hs le_rfl)).map

end Register

namespace Register

variable [Finite α] {n a m b : ι → ℕ}

/-- Add a cold bits (low), b hot bits (high). -/
def padBoth {B : ScaledFamily ι} (e : n = a+m+b) (x : Register B m α) : Register B n α :=
  splice e (splice (a := a) rfl (anchor _ _ 0) x) (anchor _ _ 1)

variable [DigitScale.Facts] {M : DigitScale ι} [Finite β]
variable (e : n = a+m+b)
variable {x : Register M.toScaledFamily m α} {y : Register M.toScaledFamily m β}
variable {g : Matrix β α (UltraGerm M.U ℂ)}

lemma arrow_padBoth (hx : Band 0 1 x) (hy : Band 0 1 y)
    {r : ι → ℕ} (hr : ∀ᶠ i in M.U, r i ≤ m i)
    (xh : x ≤ step M.toScaledFamily m α r) (yl : step M.toScaledFamily m β (m-r) ≤ y)
    (hg : M.Reach r g) :
    Arrow g (padBoth e x) (padBoth e y) ↔ Arrow g x y := by
  have ys := splice_mono (M := M) (a := a) rfl (le_refl (anchor _ _ 0)) yl
  rw [splice_high_step] at ys
  rw [padBoth, padBoth, arrow_splice_low e
    (band_splice rfl (band_anchor _ _ le_rfl zero_le_one) hx).upper ys,
    arrow_splice_high rfl hy.lower xh hg]
  · exact .of_forall fun _ => Nat.add_le_add_left (Nat.sub_le ..) _
  · exact hg.mono (hr.mono fun i hi => by simp only [Pi.sub_apply, Pi.add_apply]; omega)

lemma arrow_padBoth_small (hx : Band 0 1 x) (hy : Band 0 1 y) (hg : M.Small g) :
    Arrow g (padBoth e x) (padBoth e y) ↔ Arrow g x y :=
  arrow_padBoth (r := 0) e hx hy (.of_forall fun _ => Nat.zero_le _)
    (by rw [step_zero]; exact hx.upper)
    (by rw [show m - 0 = m from rfl, step_full]; exact hy.lower)
    (DigitScale.reach_zero.mpr hg)

lemma arrow_padBoth_wide {x : FullRegister M α} {y : FullRegister M β} (e : n = a+M.width+b)
    (hx : x.Padded) (hy : y.Padded) (hg : M.Wide g) :
    Arrow g (padBoth e x) (padBoth e y) ↔ Arrow g x y := by
  refine arrow_padBoth e hx.band hy.band (.of_forall fun i =>
      (M.half_le i).trans (Nat.le_add_right ..))
    (hx.half.2.trans (step_anti _ _ _ (.of_forall fun i => ?_)))
    ((step_anti _ _ _ (.of_forall fun i => ?_)).trans hy.half.1)
    hg.reach_half
  · rw [Pi.sub_apply, DigitScale.half]; omega
  · rw [Pi.add_apply, Pi.sub_apply, DigitScale.width, DigitScale.half]; omega

end Register

namespace Register

variable [DigitScale.Facts] {M : DigitScale ι} [Finite α] [Finite β]
variable {n a : ι → ℕ}
variable {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
variable {g : Matrix β α (UltraGerm M.U ℂ)}

lemma lowBits_arrow (ha : a ≤ n) (hx : Band 0 1 x) (hy : Band 0 1 y)
    (xl : step M.toScaledFamily n α a ≤ x) (yl : step M.toScaledFamily n β a ≤ y) (hg : M.Small g) :
    Arrow g (lowBits a x) (lowBits a y) ↔ Arrow g x y := by
  let e := eq_add_sub_bits ha
  conv_rhs => rw [eq_splice_low e hx xl, eq_splice_low e hy yl]
  rw [arrow_splice_low e (hx.lowBits ha).upper (s := a)
    (by rw [step_full]; exact (hy.lowBits ha).lower) (.of_forall fun _ => le_rfl)]
  rwa [show a - a = 0 by ext; simp, DigitScale.reach_zero]

lemma highBits_arrow (ha : a ≤ n) (hx : Band 0 1 x) (hy : Band 0 1 y)
    (xh : x ≤ step M.toScaledFamily n α (n-a)) (yh : y ≤ step M.toScaledFamily n β (n-a)) (hg : M.Small g) :
    Arrow g (highBits a x) (highBits a y) ↔ Arrow g x y := by
  let e := eq_sub_add_bits ha
  conv_rhs => rw [eq_splice_high e hx xh, eq_splice_high e hy yh]
  rw [arrow_splice_high e (hy.highBits ha).lower
    (by rw [step_zero]; exact (hx.highBits ha).upper) (DigitScale.reach_zero.mpr hg)]

end Register

end OAI.NumberTheory.Transcendence.Schanuel
