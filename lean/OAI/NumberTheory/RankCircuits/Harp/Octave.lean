/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Note
public import OAI.NumberTheory.RankCircuits.NSA.Mix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open EC

variable (E : Env)

@[internal] def octave (i : ℕˢ) := radix E ^ i

@[simp] theorem octave_zero : octave E 0 = 1 := by standardize; exact pow_zero _

theorem octave_cast (i : ℕˢ) : (octave E i : ℝˢ) = primeBase E ^ i := by
  standardize; exact Nat.cast_pow ..

theorem octave_depth : octave E (depthN E) = masterN E := by standardize; rfl

@[scoped trop_trigger hnatCast] theorem octave_pos (i : ℕˢ) : 1 ≤ (octave E i : ℝˢ) := by
  rw [octave_cast]
  have : 1 ≤ primeBase E := by trop
  standardize with this; exact one_le_pow₀ this

theorem octave_step (i : ℕˢ) :
    (octave E (i+1) : ℝˢ) = octave E i * primeBase E := by
  rw [octave_cast, octave_cast]
  standardize; exact pow_succ ..

/-- Resolution radius at the i-th octave. -/
@[internal, trop_unfold] def octaveRate (q : ℝˢ) (i : ℕˢ) : ℝˢ :=
  q * (octave E i : ℝˢ)^2

/-- Bandwidth floor, even for "dense" scores.
The palette bought at working top precision cannot afford
fully dense probes in this sparse-proof setting. -/
@[trop_unfold] abbrev gravel := (Q 1240000)⁻¹

/-- Rung admitted for bandwidth b. -/
@[internal] def EmitAt (q b : ℝˢ) (i : ℕˢ) : Prop :=
  i = 0 ∨ octaveRate E q i ≤ min (max b gravel) 1

@[simp] theorem emit_zero (q b) : EmitAt E q b 0 := .inl rfl

theorem emit_mono {q b b' : ℝˢ} (h : b ≤ b') {i} :
    EmitAt E q b i → EmitAt E q b' i :=
  Or.imp_right (fun h' => h'.trans (min_le_min_right _ (max_le_max_right _ h)))

section
variable {E} {q b : ℝˢ}

theorem rate_up (q) (i j) :
    octaveRate E q (i+j) = octaveRate E q i * (octave E j : ℝˢ)^2 := by
  rw [octaveRate,octaveRate,octave_cast,octave_cast,octave_cast]
  standardize; rw [pow_add]; ring

theorem octave_unit : (octave E 1 : ℝˢ) = primeBase E := by
  rw [octave_cast]; standardize; simp

theorem emit_prefix (hq : 0 < q) {i j} (h : i ≤ j) :
    EmitAt E q b j → EmitAt E q b i := by
  obtain ⟨k,rfl⟩ : ∃ k, j = i+k := by standardize with h; exact Nat.exists_eq_add_of_le h
  rintro (e|e)
  · left; standardize with e; omega
  · right
    rw [rate_up] at e
    exact le_trans (le_mul_of_one_le_right (by trop)
      (one_le_pow₀ (octave_pos E k))) e


/-- Above the gravel firing threshold for the next octave. -/
@[internal, trop_unfold] def Literal (E : Env) (q : ℝˢ) := gravel < q * primeBase E ^ 2

theorem literal (E : Env) (h : gravel ≤ q) : Literal E q :=
  h.trans_lt (lt_mul_of_one_lt_right (by trop)
    (one_lt_pow₀ (by trop) (by decide)))

theorem Literal.pos (h : Literal E q) : 0 < q := by trop

theorem Literal.emit (h : Literal E q) (i) : EmitAt E q 0 i ↔ i = 0 := by
  refine ⟨fun he => ?_, fun e => .inl e⟩
  by_contra ne
  have pos : 1 ≤ i := by standardize with ne; omega
  rcases emit_prefix h.pos pos he with e|e
  · exact one_ne_zero e
  rw [octaveRate,octave_unit,max_eq_right (by trop)] at e
  exact not_le.mpr h (le_min_iff.mp e).1

end

abbrev Rung := HFin (depthN E + 1)

@[scoped trop_trigger hnatCast]
theorem card_rung : (hcard (Rung E) : ℝˢ) = Q 200 ^ 8 + 1 := by
  rw [←depthN_cast E]; standardize; simp

scoped instance : gS.Small (Rung E) := ⟨inferInstance, by trop⟩

@[internal] def rungZero : Rung E := ★(⟨0,Nat.zero_lt_succ _⟩)

@[simp] theorem val_rungZero : hval (rungZero E) = 0 := by standardize; rfl

open Classical

/-- Normalizer for emission weights (total octave rate). -/
@[internal] def octaveTotal (q b : ℝˢ) :=
  hsum fun i : Rung E => if EmitAt E q b (hval i) then octaveRate E q (hval i) else 0

theorem le_octaveTotal {q b} (hq : 0 ≤ q) {i : Rung E} (h : EmitAt E q b (hval i)) :
    octaveRate E q (hval i) ≤ octaveTotal E q b := by
  standardize with hq h
  rw [FMeasure.eval_count]
  refine le_trans ?_ (Finset.single_le_sum (by intros; split; exact mul_nonneg hq (sq_nonneg _); exact le_rfl)
    (@Finset.mem_univ _ (Fintype.ofFinite _) i))
  rw [ite_eq_left h]

@[simp] theorem octaveRate_zero (q) : octaveRate E q 0 = q := by
  rw [octaveRate, octave_zero]; norm_num

theorem octaveTotal_ge {q} (hq : 0 ≤ q) (b) : q ≤ octaveTotal E q b := by
  simpa only [val_rungZero, octaveRate_zero] using
    le_octaveTotal E (b := b) (i := rungZero E) hq (by rw [val_rungZero]; exact emit_zero ..)

theorem octaveTotal_dense {q} (hq : Literal E q) : octaveTotal E q 0 = q := by
  have e (i : Rung E) :
      (if EmitAt E q 0 (hval i) then octaveRate E q (hval i) else 0) =
      if i = rungZero E then q else 0 := by
    rw [show EmitAt E q 0 (hval i) ↔ i = rungZero E by rw [hq.emit]; standardize; rw [Fin.ext_iff]]
    split
    · subst i; rw [val_rungZero,octaveRate_zero]
    · rfl
  unfold octaveTotal; simp_rw [e]
  standardize; rw [FMeasure.eval_count]
  rw [Finset.sum_eq_single_of_mem ⟨0,by simp⟩ (@Finset.mem_univ _ (Fintype.ofFinite _) _)]
  · rw [ite_eq_left rfl]
  · exact fun _ _ hi => ite_eq_right hi

theorem octaveTotal_upper (q b) :
    octaveTotal E q b ≤ (hcard (Rung E) : ℝˢ) * max q (max b gravel) := by
  unfold octaveTotal hsum hsumOn
  rw [← HFinset.card_univ, ← HMeasure.mass_count, ← heval_const]
  refine heval_mono (I := Rung E) _ (by legal) (by legal) fun i => ?_
  split
  · rename_i h
    rcases h with h | h
    · rw [h,octaveRate_zero]; exact le_max_left ..
    · grind
  · exact le_max_of_le_right (le_max_of_le_right (by trop))

theorem octaveTotal_lower {q} (hq : (master E)⁻¹ ^ 2 ≤ q) (b) :
    min (max b gravel) 1 ≤ octaveTotal E q b * primeBase E ^ 2 := by
  have qp : 0 ≤ q := by trop
  have endpay : 1 ≤ octaveRate E q (depthN E) := by
    rw [octaveRate, octave_depth, master_cast,← div_le_iff₀ (by trop),one_div,← inv_pow]; exact hq
  by_contra! h
  have cheap (i : ℕˢ) (hi : i ≤ depthN E) (he : EmitAt E q b i) :
      octaveRate E q i ≤ octaveTotal E q b := by
    obtain ⟨j,rfl⟩ : ∃ j : Rung E, i = hval j := by
      standardize with hi; exact ⟨⟨i,Nat.lt_succ_of_le hi⟩, rfl⟩
    exact le_octaveTotal E qp he
  have step (i) (hi : i ≤ depthN E) (he : EmitAt E q b i) : EmitAt E q b (i+1) := by
    right
    rw [octaveRate, octave_step,mul_pow,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (cheap i hi he) (sq_nonneg _)).trans h.le
  have hi : EmitAt E q b (depthN E) := by
    have zero := emit_zero E q b
    suffices ∀ i ≤ depthN E, EmitAt E q b i from this _ le_rfl
    standardize with zero step
    intro i
    induction i with
    | zero => exact fun _ => zero
    | succ i ih =>
      intro hi
      exact step i (Nat.le_of_succ_le hi) (ih (Nat.le_of_succ_le hi))
  exact (h.trans_le (min_le_right _ _)).not_ge
    (one_le_mul_of_one_le_of_one_le (endpay.trans (cheap _ le_rfl hi)) (one_le_pow₀ (by trop)))

@[internal] def emittedRate (q b : ℝˢ) (i : Rung E) : ℝˢ :=
  if EmitAt E q b (hval i) then octaveRate E q (hval i) else 0

theorem emittedBound {q} (h : 0 ≤ q) (b i) :
    0 ≤ emittedRate E q b i ∧ emittedRate E q b i ≤ max q 1 := by
  unfold emittedRate
  split
  · refine ⟨by trop, ?_⟩
    rename_i he
    rcases he with e|e
    · rw [e,octaveRate_zero]; exact le_max_left ..
    · exact (le_min_iff.mp e).2.trans (le_max_right ..)
  · trop

theorem octaveTotal_res {G : Scale} [G.Small (Rung E)] {q} (hq : 0 ≤ q) (m : G.Mod q) (b) :
    G.res (octaveTotal E q b) =
      Scale.sum (fun i => G.res (emittedRate E q b i)) :=
  (reval_res (HMeasure.count (HFinset.univ (Rung E)))
    (g := emittedRate E q b) (by legal) (fun i => by trop [emittedBound E hq b i])).symm

end OAI.NumberTheory.RankCircuits.Harp
