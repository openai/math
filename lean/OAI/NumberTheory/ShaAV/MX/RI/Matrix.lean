module
public import OAI.NumberTheory.ShaAV.MX.RI.HasRI
public import OAI.NumberTheory.ShaAV.MX.RI.Short

/-!
# Matrix estimates for packet interpolation
-/

@[expose] public section

namespace SAV.MX.RI

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Matrix

variable {K : Amb} {S : Set Nat.Primes} {a b c : ℝ}
variable {ι κ τ : Type*}

def Affordable (K : Amb) (S : Set Nat.Primes) (a : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ i j, Short K S a (A i j)

namespace Affordable

variable {A B : Matrix ι κ ℂ}

lemma mono (h : Affordable K S a A) (hab : a ≤ b) : Affordable K S b A :=
  fun i j ↦ (h i j).mono hab

lemma scale {L : Amb} {T : Set Nat.Primes}
    (h : Affordable K S a A) (hK : K ≤ L) (hS : S ⊆ T) :
    Affordable L T a A :=
  fun i j ↦ (h i j).scale hK hS

lemma add (ha : Affordable K S a A) (hb : Affordable K S a B) :
    Affordable K S (a+1) (A+B) :=
  fun i j ↦ (ha i j).add (hb i j)

lemma sub (ha : Affordable K S a A) (hb : Affordable K S a B) :
    Affordable K S (a+1) (A-B) :=
  fun i j ↦ (ha i j).sub (hb i j)

lemma smul (ha : Affordable K S a A) {x : ℂ} (hx : Short K S b x) :
    Affordable K S (b+a) (x • A) :=
  fun i j ↦ hx.mul (ha i j)

lemma mul [Fintype κ] {D : Matrix κ τ ℂ}
    (ha : Affordable K S a A) (hd : Affordable K S b D)
    (hc : (Fintype.card κ : ℝ) ≤ Real.exp c) :
    Affordable K S (a+b+c) (A * D) := by
  intro i j
  rw [mul_apply]
  exact Short.sum_univ hc fun k ↦ (ha i k).mul (hd k j)

lemma one [DecidableEq ι] : Affordable K S 0 (1 : Matrix ι ι ℂ) := by
  intro i j
  rw [one_apply]
  split
  · exact Short.one
  · exact Short.zero

variable [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℂ}

lemma det (h : Affordable K S a M) (hn : (Fintype.card ι : ℝ) ≤ a) :
    Short K S (2*a^2) M.det := by
  have ha : 0 ≤ a := le_trans (by positivity) hn
  have hn' : (Fintype.card (Equiv.Perm ι) : ℝ) ≤ Real.exp (Fintype.card ι * a) := by
    rw [Fintype.card_perm, Real.exp_nat_mul]
    apply le_trans (Nat.cast_le.mpr (Nat.factorial_le_pow _))
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (hn.trans (by linarith [Real.add_one_le_exp a])) _
  rw [det_apply']
  refine (Short.sum_univ (a := Fintype.card ι * a) hn' ?_).mono ?_
  · intro σ
    have hs : Short K S (Fintype.card ι * a) (∏ i, M (σ i) i) :=
      Short.prod (s := Finset.univ) fun i _ ↦ h (σ i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp|hp
    · simpa [hp] using hs
    · simpa [hp] using hs.neg
  · nlinarith

lemma adjugate (h : Affordable K S a M) (hn : (Fintype.card ι : ℝ) ≤ a) :
    Affordable K S (2*a^2) M.adjugate := by
  intro i j
  rw [adjugate_apply]
  refine det ?_ hn
  intro x y
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  · exact Short.one.mono (le_trans (by positivity) hn)
  · exact Short.zero
  · exact h x y

end Affordable

/-- Integral matrix at a world. -/
def IntAt (w : World) (A : Matrix ι κ ℂ) : Prop := ∀ i j, w.v (A i j) ≤ 1

lemma Affordable.intAt {A : Matrix ι κ ℂ} (h : Affordable K S a A)
    {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : p ∉ S) : IntAt (.fin e) A :=
  fun i j ↦ (h i j).integral e hp

namespace IntAt

variable {A B : Matrix ι κ ℂ} {w : World}

lemma smul (ha : IntAt w A) {x : ℂ} (hx : w.v x ≤ 1) : IntAt w (x • A) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one₀ hx (w.v.nonneg _) (ha i j)

variable [Mist.Ultra w.v]

lemma add (ha : IntAt w A) (hb : IntAt w B) : IntAt w (A+B) :=
  fun i j ↦ (Mist.Ultra.na ..).trans (max_le (ha i j) (hb i j))

lemma mul [Fintype κ] {D : Matrix κ τ ℂ} (ha : IntAt w A) (hd : IntAt w D) :
    IntAt w (A * D) := by
  intro i j
  rw [mul_apply]
  apply le_trans (w.v_sum _ _ zero_le_one ?_)
  · rw [w.loss_ultra, one_mul]
  intro k _
  rw [map_mul]
  exact mul_le_one₀ (ha i k) (w.v.nonneg _) (hd k j)

end IntAt

end SAV.MX.RI
