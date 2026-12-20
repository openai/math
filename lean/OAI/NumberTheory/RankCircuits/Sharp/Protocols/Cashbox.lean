module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sealed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

namespace Cashbox

variable {k : ℕ}

section
omit [NumberField K]

/-- Radix register: start at 0, update k times. -/
def roll (n : ℕ) (f : Fin k → 𝓞 K) : ℕ → 𝓞 K
  | 0 => 0
  | i+1 => roll n f i * n + if h : i < k then f ⟨i,h⟩ else 0

theorem step (n) (f : Fin k → 𝓞 K) {i : ℕ} (h : i < k) :
    roll n f (i+1) = roll n f i * n + f ⟨i,h⟩ := by rw [roll,dite_eq_left h]

theorem har_step (n) (f : Fin k → 𝓞 K) {i} (h : i < k) (σ : Arch K) :
    har σ (roll n f (i+1)) = n * har σ (roll n f i) + har σ (f ⟨i,h⟩) := by
  rw [step _ _ h,map_add,←nsmul_eq_mul',map_nsmul,nsmul_eq_mul]

end


/-- Projective target for the register at step i. -/
def mirror (n k i : ℕ) (a : 𝓞 K) (σ : Arch K) : ℝ :=
  (har σ a / (n:ℝ)^k) * (n:ℝ)^i

/-- New signals: deviation from rounded targets. -/
def digit (n : ℕ) (f : Fin k → 𝓞 K) (i : Fin k) :=
  roll n f i - HR.approx (mirror n k i (roll n f k))

theorem decode {n} {f g : Fin k → 𝓞 K}
    (e : roll n f k = roll n g k) (d : ∀ i, digit n f i = digit n g i) :
    f = g := by
  have r (j) (h : j ≤ k) : roll n f j = roll n g j := by
    rcases h.eq_or_lt with rfl | l
    · exact e
    simpa [digit,e] using d ⟨j,l⟩
  funext i
  have h := r (i.val+1) i.isLt
  rw [step _ _ i.isLt,step _ _ i.isLt,r i i.isLt.le] at h
  exact add_left_cancel h

section Bounds
variable {n : ℕ} (p : 2 ≤ n) {f : Fin k → 𝓞 K} {w : ℝ}
         (h : ∀ i, Encoder.Cube w (f i))
include p h

omit [NumberField K] in
theorem close {i} (le : i ≤ k) (σ : Arch K) :
    |har σ (roll n f i) - mirror n k i (roll n f k) σ| ≤ exp w / (n-1) / 2 := by
  induction le using Nat.decreasingInduction with
  | self =>
    have nz : (n:ℝ)^k ≠ 0 := by lcash only [p]
    rw [mirror,div_mul_cancel₀ _ nz]
    lcash only [p]
  | @of_succ i lt ih =>
    have s : mirror n k (i+1) (roll n f k) σ = n * mirror n k i (roll n f k) σ := by
      unfold mirror; rw [pow_succ]; ring
    rw [har_step _ _ lt,s] at ih
    lcash only [p,h ⟨i,lt⟩ σ,ih]

omit [NumberField K] in
theorem last : Encoder.Cube (w + k * log n) (roll n f k) := by
  intro σ
  have i := close p h (Nat.zero_le _) σ
  rw [roll,map_zero,mirror,pow_zero,mul_one] at i
  rw [exp_add, exp_nat_mul, exp_log (by lcash only [p])]
  lcash only [p,i]

theorem smaller {v : ℝ} (e : exp w / (n-1) + 2 * HR.rad K ≤ exp v) (i : Fin k) :
    Encoder.Cube v (digit n f i) := by
  intro σ
  rw [digit,map_sub]
  cash only [close p h i.isLt.le σ,
    HR.approx_close (mirror n k i (roll n f k)) σ,e]

end Bounds

variable {ι : K →+* F} {b : Band} {m : ℕ} {x : Desk P α} {f : α → Fin k → 𝓞 K}

theorem tag_roll (h : Mark ι b m x f) (n i) :
    PowerTag ι b m x (fun a => roll n (f a) i) := by
  induction i with
  | zero => simpa [roll] using (PowerTag.const x (0 : 𝓞 K))
  | succ i ih =>
    by_cases e : i < k
    · simp_rw [step _ _ e]
      exact (ih.mul_const n).add (h ⟨i,e⟩)
    · simp_rw [roll,dite_eq_right e,add_zero]
      exact ih.mul_const n


theorem tag_digit (h : Mark ι b m x f) {n : ℕ}
    (v : x.Vanish (fun a => roll n (f a) k)) :
    Mark ι b m x (fun a => digit n (f a)) :=
  fun i => (tag_roll h n i).sub
    (v.comp (fun z => HR.approx (mirror n k i z))).powerTag

end Cashbox

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
