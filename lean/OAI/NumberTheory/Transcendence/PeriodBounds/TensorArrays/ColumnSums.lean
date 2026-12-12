module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.CommonScale
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ChargeBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumAsymptotics

/-!
# Summing column volumes

Including polynomial arrays and changing palettes. The palette need only
be bounded in radius.

Adapted from TensorArrays.Literal (`fuel_mild`), uses
Schanuel.Presentation.SumAsymptotics, Schanuel.Presentation.TotalVolume and PadicSchanuel counterpart
(summed total estimates); also cf. Schanuel.Presentation.DirectSum.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Filter Topology

variable {ι : Type}

private lemma log_nn (n : ℕ) : 0 ≤ Real.log n := by
  cases n with
  | zero => simp
  | succ n => exact Real.log_nonneg (Nat.one_le_cast.mpr (by omega))

private lemma eps_log {b : ChargeScale ι} {n : ι → ℕ} (h : b.Polyn n) :
    Tendsto (fun i => b.eps i * Real.log (n i)) b.U (𝓝 0) := by
  have pos : ∀ᶠ i in b.U, 0 < max (n i) 1 := .of_forall fun i => by omega
  have k : b.Mild (fun i => Real.log (n i)) :=
    ((h.max (.const _)).mild_log pos).of_le (fun i => by cases n i <;> simp)
  exact k.tendsto (fun _ => log_nn _)

lemma negligible {l : Filter ι} {f size r : ι → ℝ} {d : Bulk ι}
    (bound : ∀ᶠ i in l, |f i| ≤ size i * r i)
    (hs : Cap l (fun i => size i / d i))
    (npos : ∀ i, 0 ≤ size i)
    (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => f i / d i) l (𝓝 0) := by
  have h : Tendsto (fun i => (size i / d i) * r i) l (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero (hs.of_le fun i => by
      rw [Function.comp_apply, Real.norm_of_nonneg (div_nonneg (npos i) (d.pos i).le)]) hr
  refine squeeze_zero_norm' (bound.mono ?_) h
  intro i hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (d.pos i), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hi (d.pos i).le

lemma entropy_total {b : ChargeScale ι} {J : Frame ι} (h : b.Polyn (fun i => Fintype.card (J i)))
    {size w : ι → ℝ} {d : Bulk ι}
    (hs : ∀ i, 0 ≤ size i) (hsize : Cap b.U (fun i => size i / d i))
    (hw : Cap b.U (fun i => |w i| / b.eps i))
    (p : ∀ i, J i → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hp' : ∀ i, (∑ j, p i j) = 0 ∨ (∑ j, p i j) = 1) :
    Tendsto (fun i => size i * w i * (-∑ j, p i j * Real.log (p i j)) / d i) b.U (𝓝 0) := by
  obtain ⟨L,hL⟩ := hw
  refine negligible (r := fun i => L * (b.eps i * Real.log (Fintype.card (J i))))
    ?_ hsize hs (by simpa using (eps_log h).const_mul L)
  refine hL.mono fun i hi => ?_
  have e : -∑ j, p i j * Real.log (p i j) = SumAsymptotics.income (p i) := by
    rcases hp' i with e|e <;> simp [SumAsymptotics.income,e]
  rw [mul_assoc, abs_mul, abs_of_nonneg (hs i), abs_mul, e,
    abs_of_nonneg (SumAsymptotics.income_nonneg (hp i)), ← mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ (hs i)
  have w := (div_le_iff₀ (b.eps_pos i)).mp hi
  refine mul_le_mul w ((SumAsymptotics.income_le (hp i)).trans ?_)
    (SumAsymptotics.income_nonneg (hp i)) ((abs_nonneg _).trans w)
  refine mul_le_of_le_one_left (log_nn _) ?_
  rcases hp' i with e|e <;> rw [e]
  exact zero_le_one

lemma trim_eq_of_bound {U : Ultrafilter ι} {d : Bulk ι} {f g size r : ι → ℝ}
    (hs : Cap U (fun i => size i / d i))
    (npos : ∀ i, 0 ≤ size i)
    (hr : Tendsto r U (𝓝 0))
    (bound : ∀ᶠ i in U, |f i - g i| ≤ size i * r i) :
    trim U (fun i => f i / d i) = trim U (fun i => g i / d i) := by
  rw [OAI.Analysis.trim_eq_iff]
  simp only [← sub_div]
  exact negligible bound hs npos hr

lemma Tray.vol_rad [Hot] (C : PriceSystem ι) {d : Bulk ι} {X : Frame ι}
    {p} (t : Tray C.mood d X p)
    (a : ∀ i, (p i).clay.Ink) (ha : Cap C.U (fun i => (a i).portLayout.rad / C.eps i)) :
    vol (t.lat C) = trim C.U (fun i => (p i).weight (C.wheel i) (a i) / d i) := by
  have hn := t.clay.number.of_le (fun i => le_max_right 1 _)
  have hf := (fuel_small _ t.clay.std.rad ha (hn.mul hn)).const_mul 4
  rw [mul_zero] at hf
  rw [t.vol_lat C t.clay.std]
  refine trim_eq_of_bound t.clay.size (fun _ => Clay.size_nonneg _) hf (.of_forall fun i => ?_)
  refine (Tablet.retag ..).trans ?_
  rw [show (4:ℝ) = 2 * 2 by norm_num, mul_assoc 2 2, ← mul_assoc (Clay.size _), mul_two]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num)
    (fuel_nonneg _ _ _ (C.t_pos i).le))
  have h : (Fintype.card ((p i).K ⊕ X i) : ℝ) ≤ (p i).clay.size := (p i).pack_size (a i)
  exact add_le_add h (le_trans (by simp) h)

namespace Tablet

variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
  (p : ∀ i, Tablet (X i)) (a : ∀ i, (p i).clay.Ink)

abbrev nestStd : (sigma p).clay.Ink :=
  Clay.nest (bricks p) a (Stamp.std _)

omit [∀ i, Fintype (X i)] in
lemma nestStd_rad {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, (a i).portLayout.rad ≤ r) :
    (nestStd p a).portLayout.rad ≤ r := by
  change (Stamp.std (fun i => (a i).portLayout)).portLayout.rad ≤ _
  rcases isEmpty_or_nonempty I with _|_
  · rw [Stamp.std_blank]
    exact (PortLayout.rad_atom_le 0 Unit).trans (by rwa [abs_zero])
  · rw [Stamp.std_book]
    exact PortLayout.rad_sigma_le _ h

lemma sigma_weight [Hot] (o : Wheel) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, (a i).portLayout.rad ≤ r) :
    |(sigma p).weight o (nestStd p a) - ∑ i, (p i).weight o (a i)| ≤
      (sigma p).clay.size * r * Real.log (Fintype.card I) := by
  rcases isEmpty_or_nonempty I with _|_
  · have : IsEmpty (sigma p).K :=
      inferInstanceAs (IsEmpty (Σ i, (p i).K))
    have e : (sigma p).weight o (nestStd p a) = 0 := by
      unfold weight Wheel.tally Wheel.total
      simp [pack]
    simp [e]
  have k : (∑ i, ((p i).pack (a i)).size) ≤ (sigma p).clay.size := by
    exact Finset.sum_le_sum (fun i _ => pack_size ..) |>.trans_eq
      (Clay.sigma_size (bricks p)).symm
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k hr) (log_nn _))
  rw [weight,nestStd,Stamp.std_book]
  change |o.tally ((sigma p).pack (nestBook p a)) - _| ≤ _
  rw [sigma_pack]
  induction o using Wheel.split with
  | arch b => exact Totals.sigma b (fun i => (p i).pack (a i)) h
  | frost _ b => exact ValuedVolumeLaws.sigma b (fun i => (p i).pack (a i)) h

end Tablet

namespace Run

variable [Hot] (C : PriceSystem ι) {d : Bulk ι} {J : Frame ι} {X : Band J} {p : Pages X}

lemma Row.sumWeight (t : Row C.mood d p) (a : Palette p) (h : Calm C.toChargeScale p a) :
    vol (t.lat C) = trim C.U (fun i => sumWeight C p a i / d i) := by
  obtain ⟨L,h⟩ := h
  let r i := |L| * C.eps i
  have rr i : 0 ≤ r i := mul_nonneg (abs_nonneg _) (C.eps_pos i).le
  have hr := h.mono fun i hi j =>
    (div_le_iff₀ (C.eps_pos i)).mp ((hi j).trans (le_abs_self _))
  refine (t.tray.vol_rad C (fun i => Tablet.nestStd (p i) (a i)) ⟨|L|,hr.mono ?_⟩).trans ?_
  · intro i hi
    exact (div_le_iff₀ (C.eps_pos i)).mpr (Tablet.nestStd_rad (p i) _ (rr i) hi)
  have g : Tendsto (fun i => r i * Real.log (Fintype.card (J i))) C.U (𝓝 0) := by
    simpa only [mul_zero,r,mul_assoc] using (eps_log t.count).const_mul |L|
  exact trim_eq_of_bound t.clay.size (fun _ => Clay.size_nonneg _) g (hr.mono fun i hi =>
    (Tablet.sigma_weight _ _ _ (rr i) hi).trans_eq (mul_assoc ..))

end Run

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
