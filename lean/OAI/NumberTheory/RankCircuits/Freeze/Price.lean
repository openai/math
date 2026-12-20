module

public import OAI.NumberTheory.RankCircuits.Igneous.Rate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq

variable (E : EC.Env) (l : Level)

abbrev hor : Hy Bool := std true
abbrev ver : Hy Bool := std false

@[internal] def baseDensity (h : Hy Bool) : ℝˢ :=
  depthRate E l * boost h * columnBase^2 / master E

@[scoped trop_trigger baseDensity]
theorem baseDensity_eq (h : Hy Bool) :
    baseDensity E l h = depthRate E l * boost h * columnBase^2 / master E := rfl

@[internal] def targetPrice (h : Hy Bool) : ℝˢ :=
  if h = hor then (Q 3000)⁻¹ else (Q 2000)⁻¹

@[scoped trop_trigger targetPrice]
theorem targetPrice_hor : targetPrice hor = (Q 3000)⁻¹ := ite_eq_left rfl

@[scoped trop_trigger targetPrice]
theorem targetPrice_ver : targetPrice ver = (Q 2000)⁻¹ := ite_eq_right (by standardize; decide)

@[scoped trop_trigger targetPrice]
theorem targetPrice_bound (h : Hy Bool) : (Q 3000)⁻¹ ≤ targetPrice h ∧ targetPrice h ≤ (Q 2000)⁻¹ := by
  unfold targetPrice; split <;> trop

/-! ### Coarsening codec -/

def tick (base target : ℝ) (p k : ℕ) : ℕ :=
  p ^ Nat.findGreatest (fun i => base * ((p:ℝ) ^ i)^2 ≤ target) k

theorem tick_dvd (base target : ℝ) (p k : ℕ) : tick base target p k ∣ p ^ k :=
  pow_dvd_pow _ (Nat.findGreatest_le _)

theorem tick_spec {base target : ℝ} {p k : ℕ} (lo : base ≤ target)
    (hi : target < base * ((p ^ k : ℕ):ℝ)^2) :
    base * (tick base target p k : ℝ)^2 ≤ target ∧
      target < base * (tick base target p k : ℝ)^2 * p^2 := by
  let P := fun i : ℕ => base * ((p:ℝ)^i)^2 ≤ target
  let n := Nat.findGreatest P k
  rw [tick, Nat.cast_pow]
  have h : P n := Nat.findGreatest_spec (Nat.zero_le _) (by simpa [P])
  have hk : n < k := lt_of_le_of_ne (Nat.findGreatest_le _) fun e => by
    rw [e] at h
    rw [Nat.cast_pow] at hi
    exact (not_le.mpr hi) h
  have fail : ¬ P (n+1) := fun c => Nat.not_succ_le_self n (Nat.le_findGreatest hk c)
  rw [mul_assoc, ← mul_pow, ← pow_succ]
  exact ⟨h, not_le.mp fail⟩

@[internal] def encode (base target : ℝˢ) : ℕˢ :=
  ★[k := depthN E](tick base target E.ℓ k)

theorem encode_dvd (base target : ℝˢ) : encode E base target ∣ masterN E := by
  standardize; exact tick_dvd ..

theorem encode_pos (base target : ℝˢ) : 0 < encode E base target :=
  by standardize; exact pow_pos E.ell.prop.pos _

theorem encode_spec {base target : ℝˢ} (lo : base ≤ target)
    (hi : target < base * master E ^ 2) :
    base * (encode E base target : ℝˢ)^2 ≤ target ∧
      target < base * (encode E base target : ℝˢ)^2 * primeBase E ^ 2 := by
  standardize with lo hi; exact tick_spec lo hi

/-- Divisors of the master are totally ordered by divisibility. -/
theorem dvd_of_le {a b : ℕˢ} (ha : a ∣ masterN E) (hb : b ∣ masterN E)
    (h : (a:ℝˢ) ≤ b) : a ∣ b := by
  standardize with ha hb h
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow E.ell.prop).mp ha
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow E.ell.prop).mp hb
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ E.ell.prop.one_lt).mp (Nat.cast_le.mp h))

variable (h : Hy Bool)

@[internal] def levelC : ℕˢ := encode E (baseDensity E l h) (targetPrice h)

@[internal] def levelSize : ℝˢ := levelC E l h

@[scoped trop_trigger NSA.hnatCast] theorem levelC_cast :
    (levelC E l h : ℝˢ) = levelSize E l h := rfl

theorem levelC_dvd : levelC E l h ∣ masterN E := encode_dvd ..

theorem levelC_pos : 0 < levelC E l h := encode_pos ..

@[internal] def levelPrice : ℝˢ := baseDensity E l h * levelSize E l h ^ 2

@[scoped trop_trigger levelPrice] theorem levelPrice_bound :
    levelPrice E l h ≤ targetPrice h ∧ targetPrice h < levelPrice E l h * primeBase E ^ 2 :=
  encode_spec _ (by trop) (by trop)

theorem levelPrice_pos : 0 < levelPrice E l h := by trop

@[scoped trop_trigger levelSize]
theorem levelSize_spec : 0 < levelSize E l h ∧
    levelPrice E l h = baseDensity E l h * levelSize E l h ^ 2 := by
  refine ⟨?_,rfl⟩
  have c := levelC_pos E l h
  standardize with c; positivity

theorem levelPrice_eq : levelPrice E l h = baseDensity E l h * levelSize E l h ^ 2 := rfl

@[scoped trop_trigger boost] theorem boost_hor :
    boost hor = anchorFreq * shearBase ^ 2 := boost_true
@[scoped trop_trigger boost] theorem boost_ver : boost ver = 1 := boost_false

example : levelPrice E l hor ≺ₐ[Q 2000] levelPrice E l ver := by trop
example : levelPrice E l ver ≼ (Q 2000)⁻¹ := by trop
example : 1 ≺ₐ[S] levelSize E l hor := by trop
example : levelSize E l hor ≺ levelSize E l ver := by trop

theorem levelC_hv : levelC E l hor ∣ levelC E l ver :=
  dvd_of_le _ (levelC_dvd ..) (levelC_dvd ..) (by trop)

/-! ### Price of labels -/

/-- Expected MW vector length at M times one label. -/
@[internal] def ySpan : ℝˢ := hsqrt (pencilWidth / baseDensity E l ver / shearBase^2)

@[scoped trop_trigger ySpan] theorem ySpan_spec :
    0 < ySpan E l ∧ ySpan E l ^ 2 = pencilWidth / baseDensity E l ver / shearBase^2 := by
  have P : 0 < pencilWidth / baseDensity E l ver / shearBase^2 := by trop
  standardize with P
  exact ⟨Real.sqrt_pos.mpr P, Real.sq_sqrt P.le⟩

@[internal] def labelCost (c : ℕˢ) : ℝˢ :=
  (ySpan E l / c) ^ 2 / pencilWidth

theorem labelCost_ver :
    labelCost E l (levelC E l ver) = 1 / shearBase^2 / levelPrice E l ver := by
  have wp : 0 < pencilWidth := by trop
  rw [labelCost, div_pow, (ySpan_spec E l).2, levelPrice_eq, levelC_cast]
  field_simp

theorem base_hv :
    baseDensity E l hor = anchorFreq * shearBase^2 * baseDensity E l ver := by
  rw [baseDensity_eq, baseDensity_eq, boost_hor, boost_ver]
  ring

theorem labelCost_hor :
    labelCost E l (levelC E l hor) = anchorFreq / levelPrice E l hor := by
  have wp : 0 < pencilWidth := by trop
  have hp : 0 < anchorFreq := by trop
  rw [labelCost, div_pow, (ySpan_spec E l).2, levelPrice_eq, base_hv, levelC_cast]
  field_simp

/-! ### Marker multiplier -/

/-- Marker multiplier at center clock t. -/
@[internal] def colK (t : ℝˢ) : ℝˢ := columnBase * hexp (-t/2)

@[scoped trop_trigger colK]
theorem colK_spec (t : ℝˢ) :
    0 < colK t ∧ 0 < hexp t ∧ colK t ^ 2 * hexp t = columnBase^2 := by
  have h : 0 < columnBase := by trop
  standardize with h
  refine ⟨by positivity, Real.exp_pos _, ?_⟩
  rw [mul_pow, mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  ring_nf; simp

theorem colK_add (t s : ℝˢ) : colK (t+s) = colK t * hexp (-s/2) := by
  standardize
  rw [neg_add, add_div, Real.exp_add, mul_assoc]

theorem rowPrice_centered (r : Row) (t a : ℝˢ) :
    rowPrice E r (t+a) * colK t ^ 2 =
    baseDensity E (rowLevel r) (rowBit r) * hexp a := by
  have wp := master_pos E
  rw [rowPrice, rowRate, baseDensity_eq, ← (colK_spec t).2.2,
    show hexp (t+a) = hexp t * hexp a by standardize; exact Real.exp_add ..]
  field_simp

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
