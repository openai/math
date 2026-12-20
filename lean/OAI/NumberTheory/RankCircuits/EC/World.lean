module
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import OAI.NumberTheory.RankCircuits.Mist.Absolute

/-!
# Absolute values

For `w : World`, `[Mist.Ultra w.v]` expresses that `w` is finite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) (g : ℂ ≃+* ℂ) {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma v_inf (x) : (inf g).v x = ‖g x‖ := rfl

lemma v_fin (x) : (fin e).v x = ‖e x‖ := rfl

instance : Mist.Ultra (fin e).v :=
  ⟨fun x y ↦ by simp only [v_fin,map_add]; exact PadicComplex.isNonarchimedean ..⟩

@[mist_rule] lemma inf_nat (n : ℕ) : (inf g).v (n:ℂ) = n := by rw [v_inf]; simp

@[mist_rule] lemma inf_num (n : ℕ) [n.AtLeastTwo] :
    (inf g).v (OfNat.ofNat n) = n := inf_nat g n

@[mist_rule] lemma inf_int (n : ℤ) : (inf g).v (n:ℂ) = |(n:ℝ)| := by rw [v_inf]; simp

lemma not_ultra : ¬ Mist.Ultra (inf g).v := by
  intro h; mist only [(inf g).v 2]

lemma v_rat_inf (q : ℚ) : (inf g).v (q:ℂ) = |(q:ℝ)| := by rw [v_inf]; simp

lemma v_rat_fin (q : ℚ) : (fin e).v (q:ℂ) = ‖(q:ℚ_[p.val])‖ := by
  rw [v_fin,map_ratCast,←PadicComplex.norm_extends']
  congr 1
  exact (map_ratCast (algebraMap ℚ_[p.val] (Cp p)) _).symm

lemma v_int_fin (n : ℤ) : (fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_nat_fin (n : ℕ) : (fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_int_unit (n : ℤ) : (fin e).v (n:ℂ) = 1 ↔ ¬(p.val:ℤ) ∣ n := by
  mist only [show (fin e).v (n:ℂ) < 1 ↔ _ by rw [v_int_fin,Padic.norm_intCast_lt_one_iff]]

lemma v_nat_unit (n : ℕ) : (fin e).v (n:ℂ) = 1 ↔ ¬p.val ∣ n := by exact_mod_cast v_int_unit e n

@[mist_rule] lemma v_p : (fin e).v (p.val:ℂ) = (p.val:ℝ)⁻¹ := by
  rw [v_nat_fin,Padic.norm_p]

lemma v_int_both (n : ℤ) (h : n ≠ 0) :
    1 ≤ |(n:ℝ)| ∧ |(n:ℝ)|⁻¹ ≤ w.v (n:ℂ) ∧ w.v (n:ℂ) ≤ |(n:ℝ)| := by
  have one : 1 ≤ |(n:ℝ)| := by exact_mod_cast show (1:ℤ) ≤ |n| by have := abs_pos.mpr h; omega
  cases w with
  | inf => mist only [one]
  | @fin p e =>
    refine ⟨one,?_,(Mist.Ultra.int _ n).trans one⟩
    let k := padicValInt p.val n
    rw [v_int_fin,Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr h),Padic.valuation_intCast,
      zpow_neg,zpow_natCast]
    have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    apply inv_anti₀ (pow_pos pp k)
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (show (p.val:ℤ)^k ∣ n from padicValInt_dvd _))

lemma v_nat_both (n : ℕ) (h : n ≠ 0) :
    1 ≤ (n:ℝ) ∧ (n:ℝ)⁻¹ ≤ w.v (n:ℂ) ∧ w.v (n:ℂ) ≤ n := by
  simpa using w.v_int_both n (by exact_mod_cast h)

lemma v_of_pow {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^n = 1) : w.v z = 1 := by
  apply pow_left_inj₀ (w.v.nonneg z) zero_le_one hn.ne' |>.mp
  rw [← map_pow,h,map_one,one_pow]

@[mist_rule, simp] lemma v_phase (x y) : w.v (phase x y) = 1 := by
  obtain ⟨_,h,d⟩ := phase_tors x y
  exact w.v_of_pow h d

@[mist_rule, simp] lemma v_chi {n} (x y : Grid n) : w.v (Grid.chi n x y) = 1 := by simp [Grid.chi_def]

/-- Archimedean loss. -/
def loss : World → ℝ → ℝ
  | .inf _, r => r
  | .fin _, _ => 1

@[simp, mist_rule] lemma loss_inf (r) : (inf g).loss r = r := rfl

@[mist_rule] lemma loss_ultra [Mist.Ultra w.v] (r) : w.loss r = 1 := by
  cases w with
  | inf g => exact (not_ultra g inferInstance).elim
  | fin => rfl

@[simp] lemma loss_fin (r) : (fin e).loss r = 1 := rfl

@[mist_rule] lemma loss_cases (r) :
    (w.loss r = r ∧ ¬Mist.Ultra w.v) ∨ (w.loss r = 1 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl ⟨rfl, not_ultra _⟩
  | fin => exact .inr ⟨rfl,inferInstance⟩

lemma v_add (x y) : w.v (x+y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  cases w with
  | inf g => rw [loss_inf]; mist only [(inf g).v.add_le x y]
  | fin => mist only

lemma v_sub (x y) : w.v (x-y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  simpa [sub_eq_add_neg] using w.v_add x (-y)

lemma v_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.v (f i) ≤ r) :
    w.v (∑ i ∈ s, f i) ≤ w.loss s.card * r := by
  cases w with
  | inf =>
    simp only [v_inf,map_sum,loss_inf] at *
    exact norm_sum_le_of_le s (n := fun _ ↦ r) h |>.trans (by simp)
  | fin e =>
    simp only [loss_fin,one_mul]
    rcases s.eq_empty_or_nonempty with rfl|sn
    · simpa
    exact (Mist.Ultra.na.apply_sum_le_sup sn).trans (Finset.sup'_le _ _ h)

end OAI.NumberTheory.RankCircuits.EC.World
