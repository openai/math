module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Volley

/-!
# Finite-precision arithmetic
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC Filter

variable {p : ℕ} [Fact p.Prime]

variable [Theory] [WittData] {s : Stage} {a : Side}

lemma gauss_chip {r : ℝ} (hr : 0 < r) (z : AinfC p) :
    B.gauss r (chip z) = chipGauss r z :=
  B.gauss_ofLaurent (Region.mem_allPlus.mpr hr) _

lemma chip_int (x : ℤ_[p]) :
    chip ((trialRules p).ι x) = algebraMap ℚ_[p] _ x :=
  B.ofWitt_algebraMap x

lemma G_chip (s : Stage) (a : Side) (z : AinfC p) :
    G (σ p s a) (chip z) 0 := by
  rw [G, pRad_zero]
  exact B.gauss_ofWitt_le (Region.mem_allPlus.mpr (σ_pos ..)) _

lemma close_iff {z u : AinfC p} : Close s a z u ↔ Rep s a z (chip u) := by
  rw [Rep, G, ← map_sub, gauss_chip (σ_pos ..)]
  rfl

namespace Rep

variable {z u : AinfC p} {x y : Plus p}

lemma refl (z : AinfC p) : Rep s a z (chip z) := by rw [Rep, sub_self]; exact G.zero

lemma zero : Rep s a (0 : AinfC p) 0 := map_zero (chip (p := p)) ▸ refl _

lemma one : Rep s a (1 : AinfC p) 1 := map_one (chip (p := p)) ▸ refl _

lemma int (x : ℤ_[p]) :
    Rep s a ((trialRules p).ι x) (algebraMap ℚ_[p] _ x) :=
  chip_int x ▸ refl _

lemma p_pow (n : ℕ) :
    Rep s a ((p : AinfC p)^n) (p^n) := by simpa using refl (s := s) (a := a) ((p : AinfC p)^n)

lemma add (hx : Rep s a z x) (hy : Rep s a u y) : Rep s a (z+u) (x+y) := by
  rw [Rep, map_add, add_sub_add_comm]
  exact G.add hx hy

lemma sum {ι : Type} {t : Finset ι} {f : ι → AinfC p} {g : ι → Plus p}
    (h : ∀ i ∈ t, Rep s a (f i) (g i)) : Rep s a (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  rw [Rep, map_sum, ← Finset.sum_sub_distrib]
  exact G.sum h

lemma bound (hx : Rep s a z x) : G (σ p s a) x 0 :=
  sub_sub_cancel (chip z) x ▸ (G_chip s a z).sub (G.mono hx (by positivity))

lemma mul (hx : Rep s a z x) (hy : Rep s a u y) : Rep s a (z*u) (x*y) := by
  rw [Rep, map_mul]
  refine G.trans (y := chip z * y) ?_ ?_
  · rw [← mul_sub]
    simpa only [zero_add] using (G_chip s a z).mul hy
  · rw [← sub_mul]
    simpa only [add_zero] using G.mul hx hy.bound

lemma close (hx : Rep s a z x) (hy : Rep s a u x) : Close s a z u :=
  close_iff.mpr (G.trans hx (G.symm hy))

lemma center (hx : Rep s .terminal z x) : Rep s .center z x :=
  G.move hx (σ_pos ..) (σ_terminal_le _)

lemma of_tiny (h : G (σ p s a) x (s.b+1)) : Rep s a 0 x := by
  rw [Rep, map_zero, zero_sub]
  exact h.neg

end Rep

lemma Close.refl (z : AinfC p) : Close s a z z :=
  close_iff.mpr (Rep.refl z)

lemma Close.mul_right {x y : AinfC p} (h : Close s a x y) (z : AinfC p) :
    Close s a (x*z) (y*z) := by
  rw [close_iff, map_mul]
  exact (close_iff.mp h).mul (Rep.refl z)

lemma Close.sum {ι : Type} {t : Finset ι} {f g : ι → AinfC p}
    (h : ∀ i ∈ t, Close s a (f i) (g i)) :
    Close s a (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  rw [close_iff, map_sum]
  exact Rep.sum fun i hi => close_iff.mp (h i hi)

namespace Near

variable {U V Z : Type}

lemma sum {ι : Type} {t : Finset ι} {f g : ι → Matrix U V (AinfC p)}
    (h : ∀ i ∈ t, Near s a (f i) (g i)) :
    Near s a (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  intro j k
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact Close.sum fun i hi => h i hi j k

lemma mul_right [Fintype V] {m n : Matrix U V (AinfC p)}
    (h : Near s a m n) (r : Matrix V Z (AinfC p)) :
    Near s a (m*r) (n*r) :=
  fun i _ => Close.sum fun j _ => (h i j).mul_right _

end Near

/-- Pad adapted to clash tolerance. -/
def rate (ε : ℝ) : ℝ := min ε 1 / 4

omit [Theory] [WittData] in
lemma rate_pos {ε : ℝ} (h : 0 < ε) : 0 < rate ε := by unfold rate; positivity

abbrev fee (ε : ℝ) (s : Stage) := pad (rate ε) s

/-- Static chip at center; it is short even paying up to two pads. -/
def CenterChip (s : Stage) (ε : ℝ) (x : Plus p) : Prop :=
  ∀ (u : ℕ) (c : ℚ_[p]), ‖c‖ = 1 →
    ∃ z, Rep s .center z ((p : Plus p)^(u + fee ε s) * (c • x)) ∧
      (u ≤ fee ε s → x ≠ 0 → short s ε z)

lemma short_iff (z : AinfC p) (ε : ℝ) :
    short s ε z ↔ pRad p (ε*s.b) ≤ B.gauss 1 (chip z) := by
  rw [gauss_chip zero_lt_one]; rfl

private lemma eventual_short (x : Plus p) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in large K, x ≠ 0 →
      ∀ u ≤ fee ε s, ∀ c : ℚ_[p], ‖c‖ = 1 →
        ∀ z, Rep s .center z ((p : Plus p)^(u + fee ε s) * (c • x)) → short s ε z := by
  by_cases hx : x = 0
  · exact Eventually.of_forall fun _ h => (h hx).elim
  obtain ⟨d,hd⟩ := exists_pRad_eq p (B.gauss_pos 1 hx)
  filter_upwards [large_b K, (tendsto_natCast_atTop_atTop.comp (large_top K)).eventually
    (eventually_ge_atTop ((d+2)/(2*rate ε)))] with s hs hs'
  intro _ u hu c hc z hz
  have hrad : pRad p (min ε 1 * s.b) ≤ B.gauss 1 ((p : Plus p)^(u + fee ε s) * (c • x)) := by
    rw [B.gauss_mul, B.gauss_pow, B.gauss_p, B.gauss_smul, hc, one_mul,
      ←hd, ←pRad_nat, ←pRad_add, pRad_le_pRad, Nat.cast_add]
    have hm : s.m ≤ s.b :=
      Nat.le_of_dvd s.b_pos (dvd_of_mul_left_eq K hs.symm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity))
    rw [show min ε 1 = 4 * rate ε by unfold rate; ring]
    have he := rate_pos hε
    have h1 : d+2 ≤ s.m * (2*rate ε) := (div_le_iff₀ (by positivity)).mp hs'
    have h2 : (fee ε s : ℝ) < rate ε * s.m + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1, h2, (Nat.cast_le (α := ℝ)).mpr hu]
  rw [short_iff, B.gauss_eq_of_sub_lt _ _ ((G.move hz (σ_pos ..) (σ_le ..)).trans_lt
      ((pRad_lt_pRad.mpr (show min ε 1 * s.b < s.b + 1 from
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right ..)).trans_lt
          (lt_add_one _))).trans_le hrad))]
  exact (pRad_le_pRad.mpr (mul_le_mul_of_nonneg_right (min_le_left ..)
    (Nat.cast_nonneg _))).trans hrad


lemma centerChip (E : Extraction p) {w : Grade} {x : Plus p} (hx : Eig w x)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in large K, CenterChip s ε x := by
  filter_upwards [eventual_short x K hε, E.static hx K _ (rate_pos hε) .center] with s h hs
  intro u c hc
  obtain ⟨z,hz⟩ := hs.rep u (by simp [span])
  let c' : ℤ_[p] := ⟨c,hc.le⟩
  have hzc : Rep s .center ((trialRules p).ι c' * z)
      ((p : Plus p)^(u + fee ε s) * (c • x)) := by
    rw [Algebra.smul_def, mul_left_comm]
    exact (Rep.int c').mul hz
  exact ⟨_, hzc, fun hu hx => h hx u hu c hc _ hzc⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
