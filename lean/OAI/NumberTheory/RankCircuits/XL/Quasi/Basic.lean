module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import OAI.NumberTheory.Transcendence.Exponential.ME.Columns

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane CongruenceSubgroup PowerSeries OAI.NumberTheory.Transcendence.Exponential.ME

/-- Convergent expansion on the upper half-plane. Parameter `h` should be positive. -/
def Shows (h : ℝ) (s : PowerSeries ℂ) (f : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n => coeff n s * (Function.Periodic.qParam h z) ^ n) (f z)

namespace Shows
variable {h : ℝ} {s t : PowerSeries ℂ} {f g : ℍ → ℂ}

lemma zero (h : ℝ) : Shows h 0 0 :=
  fun _ => by simp

lemma add (hf : Shows h s f) (hg : Shows h t g) : Shows h (s + t) (f + g) :=
  fun z => by simpa [add_mul] using (hf z).add (hg z)

lemma smul (a : ℂ) (hf : Shows h s f) : Shows h (a • s) (a • f) :=
  fun z => by simpa [mul_assoc] using (hf z).mul_left a

lemma neg (hf : Shows h s f) : Shows h (-s) (-f) := by
  simpa using hf.smul (-1)

lemma sub (hf : Shows h s f) (hg : Shows h t g) : Shows h (s - t) (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma one (h : ℝ) : Shows h 1 1 := by
  intro z
  refine (hasSum_ite_eq 0 _).congr_fun ?_
  intro n
  cases n <;> simp [coeff_one]

lemma mul (hf : Shows h s f) (hg : Shows h t g) : Shows h (s*t) (f*g) := by
  intro z
  have ha := (hf z).summable.norm
  have hb := (hg z).summable.norm
  rw [Pi.mul_apply, ← (hf z).tsum_eq, ← (hg z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  refine ((summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm.hasSum).congr_fun ?_
  intro n
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.mem_antidiagonal.mp hx, pow_add]
  ring

lemma pow (hf : Shows h s f) (n : ℕ) : Shows h (s^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one h
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Shows

variable {N w w' : ℕ} {s t : PowerSeries ℂ}

/-- Holomorphic modular forms with period-one expansion. -/
def hol (N w : ℕ) : Submodule ℂ (PowerSeries ℂ) where
  carrier := {s | ∃ f : ModularForm Γ(N) w, Shows 1 s f}
  zero_mem' := ⟨0, Shows.zero _⟩
  add_mem' := by
    rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f + g, hf.add hg⟩
  smul_mem' := by
    rintro a _ ⟨f, hf⟩; exact ⟨a • f, hf.smul a⟩

lemma mem_hol :
    s ∈ hol N w ↔ ∃ f : ModularForm Γ(N) w, Shows 1 s f := Iff.rfl

lemma hol_one (N : ℕ) : (1 : PowerSeries ℂ) ∈ hol N 0 := by
  rw [mem_hol, Nat.cast_zero]
  exact ⟨ModularForm.const 1, Shows.one _⟩

lemma hol_mul (hs : s ∈ hol N w) (ht : t ∈ hol N w') :
    s * t ∈ hol N (w + w') := by
  rcases hs with ⟨f, hf⟩
  rcases ht with ⟨g, hg⟩
  rw [mem_hol, Nat.cast_add]
  exact ⟨f.mul g, hf.mul hg⟩

lemma hol_pow (hs : s ∈ hol N w) (n : ℕ) : s^n ∈ hol N (w*n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact hol_one _
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact hol_mul ih hs

/-- The weight-2 Eisenstein series. -/
def e2 : PowerSeries ℂ := mk fun n => eisCoeff 1 (-24) n

/-- Generated (weight by weight) by `hol` and E₂. -/
def qm (N w : ℕ) : Submodule ℂ (PowerSeries ℂ) :=
  Submodule.span ℂ {s | ∃ n k : ℕ, 2*n + k = w ∧ ∃ g ∈ hol N k, s = e2^n * g}

lemma qm_term (n : ℕ) (hs : s ∈ hol N w) : e2^n * s ∈ qm N (2*n + w) :=
  Submodule.subset_span ⟨n, w, rfl, s, hs, rfl⟩

lemma hol_le_qm : hol N w ≤ qm N w := fun _ h => by simpa using qm_term 0 h

lemma e2_mem_qm (N : ℕ) : e2 ∈ qm N 2 := by
  simpa using qm_term 1 (hol_one N)

lemma qm_one (N : ℕ) : (1 : PowerSeries ℂ) ∈ qm N 0 :=
  hol_le_qm (hol_one _)

lemma qm_mul (hs : s ∈ qm N w) (ht : t ∈ qm N w') :
    s * t ∈ qm N (w + w') := by
  unfold qm at hs ht
  induction hs, ht using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    rcases hx with ⟨n, k, rfl, g, hg, rfl⟩
    rcases hy with ⟨m, l, rfl, f, hf, rfl⟩
    rw [mul_mul_mul_comm, ← pow_add, add_add_add_comm, ← mul_add]
    exact qm_term _ (hol_mul hg hf)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul_left _ _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | smul_right _ _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

lemma qm_pow (hs : s ∈ qm N w) (n : ℕ) : s^n ∈ qm N (w*n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact qm_one _
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact qm_mul ih hs

end OAI.NumberTheory.RankCircuits.XL.Quasi
