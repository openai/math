module
public import OAI.NumberTheory.ShaFiniteness.Op.Script
public import OAI.NumberTheory.ShaFiniteness.Op.Cost
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

/-! # Additive exponents -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

variable {n : ℕˢ}

@[internal] private def fact (k : ℕˢ) : ℝˢ := ★((k.factorial : ℝ))

private theorem factorial_small (hn : 1 ≺ (n : ℝˢ)) :
    ∃ k : ℕˢ, (fact k) ≺ (n : ℝˢ) ∧ ∀ m, std m ≤ k := by
  obtain ⟨k,hk,hm⟩ := overspill (p := fun k => (fact k)^2 ≤ n)
    (by legal) (by
      intro m
      have e : fact (std m) = std (m.factorial : ℝ) := by standardize; rfl
      rw [e]
      have := Op.cast_pos hn
      trop)
  exact ⟨k, by trop, hm⟩

private theorem approx_exp (hn : 1 ≺ (n : ℝˢ)) (a : ℝ) :
    ∃ y : ℝˢ, HasSt (y / n) a ∧ ∀ q : ℚ, ∃ z : ℤˢ, (z : ℝˢ) = q • y := by
  obtain ⟨k,hk,hm⟩ := factorial_small hn
  have hf : 0 < fact k := by standardize; exact_mod_cast Nat.factorial_pos _
  obtain ⟨z,hz⟩ : ∃ z : ℤˢ, |(z : ℝˢ)*fact k - std a*n| ≤ fact k := by
    standardize with hf
    generalize a * (n : ℝ) = x, (k.factorial : ℝ) = y at *
    refine ⟨⌊x/y⌋, ?_⟩
    have := (le_div_iff₀ hf).mp (Int.floor_le (x/y))
    have := (div_lt_iff₀ hf).mp (Int.lt_floor_add_one (x/y))
    rw [abs_le]; constructor <;> linarith
  refine ⟨_, (HasSt.of_std a).of_approx (y := z * fact k / n) ?_, ?_⟩
  · have e : std a = std a*n/(n : ℝˢ) := by rw [mul_div_cancel_right₀ _ (Op.cast_pos hn).ne']
    rw [e, AlmostEq, ←sub_div]; trop
  intro q
  have he := hm q.den
  simp only [Rat.smul_def]
  standardize with he
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos he
  refine ⟨z * d * q.num, ?_⟩
  rw [Rat.cast_def, hd]
  push_cast
  field_simp

private theorem approx_linear (hn : 1 ≺ (n : ℝˢ)) :
    ∃ f : ℝ →ₗ[ℚ] ℝˢ, ∀ d : ℝ, HasSt (f d / n) d ∧
      ∀ q : ℚ, ∃ z : ℤˢ, (z : ℝˢ) = q • f d := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose y hy he using fun i => approx_exp hn (b i)
  let f := b.constr ℚ y
  refine ⟨f, fun d => ?_⟩
  have h : d ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem d h =>
    obtain ⟨i,rfl⟩ := h
    rw [show f (b i) = y i from b.constr_basis ..]
    exact ⟨hy i, he i⟩
  | zero =>
    rw [map_zero, zero_div]
    exact ⟨HasSt.zero, fun q => ⟨0, by rw [smul_zero]; standardize; simp⟩⟩
  | add d e _ _ hd he =>
    rw [map_add, add_div]
    refine ⟨hd.1.add he.1, fun q => ?_⟩
    obtain ⟨x,hx⟩ := hd.2 q
    obtain ⟨y,hy⟩ := he.2 q
    exact ⟨x+y, by rw [smul_add, ←hx, ←hy]; standardize; simp⟩
  | smul q d _ hd =>
    rw [map_smul]
    refine ⟨?_, fun r => by rw [smul_smul]; exact hd.2 _⟩
    rw [Rat.smul_def, Rat.smul_def, mul_div_assoc]
    exact (HasSt.ratCast q).mul hd.1

theorem qExponent_hasSt (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) :
    ∀ d, HasSt ((qExponent n p d : ℝˢ) / n) (d / Real.log p.val) := by
  obtain ⟨f,hf⟩ := approx_linear hn
  have lift (d : ℝ) : ∃ z : ℤˢ, (z : ℝˢ) = f (d / Real.log p.val) := by
    simpa using (hf (d / Real.log p.val)).2 1
  choose z hz using lift
  have inj : Function.Injective (fun x : ℤˢ => (x : ℝˢ)) := by
    intro x y h; standardize with h; exact_mod_cast h
  let g : ℝ →+ ℤˢ :=
    { toFun := z
      map_zero' := by
        apply inj; dsimp; rw [hz, zero_div, map_zero]; standardize; simp
      map_add' := fun x y => by
        apply inj; dsimp; rw [hz, add_div, map_add, ←hz, ←hz]; standardize; simp }
  exact Classical.epsilon_spec (p := fun g : ℝ →+ ℤˢ =>
      ∀ d, HasSt ((g d : ℝˢ) / n) (d / Real.log p.val))
    ⟨g, fun d => by change HasSt ((z d : ℝˢ) / n) _; rw [hz]; exact (hf _).1⟩

theorem prime_log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

theorem hasSt_lt {x y : ℝˢ} {a b : ℝ}
    (h : HasSt x a) (k : HasSt y b) (e : a < b) : x < y :=
  lt_of_not_ge fun he => e.not_ge ((k.le h).mpr (.of_le he))

theorem qExponent_strictMono (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) :
    StrictMono (qExponent n p) := by
  intro d e h
  have le := hasSt_lt (qExponent_hasSt hn p d) (qExponent_hasSt hn p e)
    ((div_lt_div_iff_of_pos_right (prime_log_pos p)).mpr h)
  have le := (div_lt_div_iff_of_pos_right (Op.cast_pos hn)).mp le
  generalize qExponent n p d = x, qExponent n p e = y at *
  standardize with le
  exact_mod_cast le

theorem qExponent_nonneg (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ qExponent n p d := by simpa using (qExponent_strictMono hn p).monotone hd

def qLog (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : ℝˢ :=
  (qExponent n p d : ℝˢ) * std (Real.log p.val)

theorem qLog_hasSt (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) (d : ℝ) :
    HasSt (qLog n p d / n) d := by
  unfold qLog
  rw [mul_div_right_comm]
  simpa [div_mul_cancel₀ _ (prime_log_pos p).ne'] using
    (qExponent_hasSt hn p d).mul (HasSt.of_std (Real.log p.val))

@[simp] theorem qLog_neg (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : qLog n p (-d) = -qLog n p d := by
  rw [qLog, qLog, map_neg]
  standardize; simp

theorem qLog_nonneg (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ qLog n p d := by
  have h := qExponent_nonneg hn p hd
  unfold qLog
  standardize with h
  exact mul_nonneg (by exact_mod_cast h) (prime_log_pos p).le

end OAI.NumberTheory.ShaFiniteness
