module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Retune

/-!
# Width range through absolute shutter

Geometric insurance checks for the reading choices of Paper 4 §§99/101.
Not comparing readings with incompatible inventories:
buy raw widths via this encoding from the start.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

set_option autoImplicit false
open Filter
open scoped Topology

variable {Leg : Type} (c : ClockData Leg)

/-- All clocks in one absolute window, including auxiliaries. -/
def LitBand (L P : ℝ) (t : c.Color) := ∀ j, t j ∈ Set.Ioo L (L + P)

/-- Exact window phase translation. -/
def rephase (L : ℝ) (t : c.Color) : c.Color := fun j => t j - L

variable {c} {L P : ℝ} {l : List Leg} {t : c.Color}

lemma LitBand.spread (h : c.LitBand L P t) : c.Spread P t :=
  fun i j i' j' => by
    unfold time
    linarith [(h ⟨_, j⟩).2, (h ⟨_, j'⟩).1]

lemma Strict.rephase (h : c.Strict l t) (x : ℝ) :
    c.Strict l (c.rephase x t) :=
  { basic :=
      { mono := fun i _ _ h' => sub_lt_sub_right (h.basic.mono i h') x
        band_lt := fun i j k => by
          simpa only [time, ClockData.rephase, sub_sub_sub_cancel_right] using h.basic.band_lt i j k
        aux := fun i => by
          simpa only [time, ClockData.rephase, sub_sub_sub_cancel_right] using h.basic.aux i }
    pairwise := h.pairwise.imp fun h' j k => sub_lt_sub_right (h' j k) x }

/-- Encode in the shutter with just a width-unit change.
Any width multiplier `x` near `exp (L + 1)` works; thus also allowing,
say, dyadic choices common to any finitely many colors at the
same phase, or separate factors on colors at different phases. -/
theorem shutter_phase [Finite Leg] (h : c.LitBand L P t) (a : c.Strict l t) :
    ∀ᶠ x in 𝓝 (Real.exp (L + 1)),
      0 < x ∧ c.Strict l (c.rephase (Real.log x) t) ∧
      c.LitBand (-1) P (c.rephase (Real.log x) t) ∧
      x • c.len (c.rephase (Real.log x) t) = c.len t := by
  have p := Real.exp_pos (L+1)
  have fit : ∀ᶠ x in 𝓝 (Real.exp (L + 1)), c.LitBand (-1) P (c.rephase (Real.log x) t) := by
    simp only [LitBand, rephase, eventually_all]
    intro j
    refine (continuousAt_const.sub (Real.continuousAt_log p.ne')).eventually
      (isOpen_Ioo.mem_nhds ?_)
    change t j - Real.log (Real.exp (L+1)) ∈ _
    rw [Real.log_exp]
    exact ⟨by linarith [(h j).1], by linarith [(h j).2]⟩
  filter_upwards [lt_mem_nhds p, fit] with x (xp : 0 < x) inside
  refine ⟨xp, a.rephase _, inside, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, len, rephase, Real.exp_sub, Real.exp_log xp]
  field_simp

/-- Exact effective prices in the shutter.
Desired leg price is split into early and late clock lengths;
desired aux price is a length difference. -/
structure DayRange (c : ClockData Leg) (l : List Leg) (L P : ℝ) (w : c.Panel → ℝ) : Prop where
  leg i : w (.inl i) / 2 ∈ Set.Ioo (Real.exp L) (Real.exp (L+P))
  aux i : w (.inr i) ∈ Set.Ioo 0 (Real.exp (L+P) - Real.exp L)
  pairwise : l.Pairwise (fun i i' => w (.inl i) < w (.inl i'))

variable [Finite Leg] {w : c.Panel → ℝ}

omit [Finite Leg] in
lemma DayRange.pitch (h : c.DayRange l L P w) (p : ℕ) (hi : Real.exp P ≤ p) :
    c.PitchRange p l w where
  pairwise := h.pairwise
  pos
    | .inl i => by linarith [(Real.exp_pos L).trans (h.leg i).1]
    | .inr i => (h.aux i).1
  spread i j := by
    have u := (h.leg i).2
    rw [Real.exp_add, mul_comm] at u
    have v : Real.exp P * Real.exp L ≤ p * (w (.inl j) / 2) :=
      mul_le_mul hi (h.leg j).1.le (Real.exp_pos _).le (Nat.cast_nonneg _)
    linarith

theorem window_price (h : c.DayRange l L P w)
    (aux : P ≤ c.auxCap.1) :
    ∃ t, c.Strict l t ∧ c.LitBand L P t ∧ c.span (c.len t) = w := by
  obtain ⟨p, hp⟩ := exists_nat_gt (Real.exp P)
  -- choose any auxiliary onset leaving room for wanted price
  have auxpick (i : c.Aux) : ∃ y, Real.exp L < y ∧ y + w (.inr i) < Real.exp (L+P) := by
    obtain ⟨y, lo, hi⟩ := exists_between
      (show Real.exp L < Real.exp (L+P) - w (.inr i) by linarith [(h.aux i).2])
    exact ⟨y, lo, by linarith⟩
  choose y low high using auxpick
  have small i : y i + w (.inr i) < Real.exp (c.auxCap.1) * y i := by
    refine (high i).trans_le ?_
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul (Real.exp_le_exp.mpr aux) (low i).le (Real.exp_pos _).le (Real.exp_pos _).le
  have clocks := (h.pitch p hp.le).splay
    (by exact_mod_cast (Real.exp_pos P).trans hp)
    y (fun i => (Real.exp_pos _).trans (low i)) small
  have fit : ∀ᶠ δ in 𝓝 (0:ℝ), c.LitBand L P (c.splay δ w y) := by
    have inBand (x : ℝ) (h : x ∈ Set.Ioo (Real.exp L) (Real.exp (L+P))) :
        Real.log x ∈ Set.Ioo L (L+P) := by
      have pos := (Real.exp_pos _).trans h.1
      exact ⟨(Real.lt_log_iff_exp_lt pos).mpr h.1, (Real.log_lt_iff_lt_exp pos).mpr h.2⟩
    simp only [LitBand, eventually_all]
    rintro ⟨i|i, j⟩
    · have ct : Continuous (fun δ => w (.inl i) * tooth δ j) := by
        unfold tooth; fun_prop
      have good := (ct.tendsto 0).eventually (isOpen_Ioo.mem_nhds
        (show w (.inl i) * tooth 0 j ∈ Set.Ioo (Real.exp L) (Real.exp (L+P)) by
          simpa [tooth, div_eq_mul_inv] using h.leg i))
      filter_upwards [good] with δ g
      exact inBand _ g
    · have pin := (h.aux i).1
      have hj : (j.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      exact .of_forall fun _ => inBand (y i + w (.inr i) * j.val)
        ⟨(low i).trans_le (le_add_of_nonneg_right (mul_nonneg pin.le (Nat.cast_nonneg _))),
         lt_of_le_of_lt (add_le_add le_rfl (mul_le_of_le_one_right pin.le hj)) (high i)⟩
  obtain ⟨δ, made, ok⟩ := (clocks.and (fit.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, made.strict, ok, made.span⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
