module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Resultant
public import OAI.NumberTheory.RankCircuits.XL.Cross.Fan
public import OAI.NumberTheory.RankCircuits.XL.Classic.Rinse
public import OAI.NumberTheory.RankCircuits.XL.Classic.Harp

/-! Semisimplicity tests on characteristic-zero families. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto Cross
open Analytic North

namespace Gliss

variable {p q r : Primes} {t : Primes → ℤ_[p]} {M B N K : ℕ}

abbrev Tide (p : Primes) (t : Primes → ℤ_[p]) := QL p →ₗ[ℤ_[p]] SymH p t
def stays (M : ℕ) (x : Tide p t) : Prop := ∀ a, Fixed (Level.full M) (x a)

variable (P : Page p t M B N)

def b (x : Tide p t) (n : ℕ) : Ear p := P.b n ∘ₗ x

def Stage (p : Primes) (t : Primes → ℤ_[p]) (M B N K : ℕ) : Prop :=
  ∀ (P : Page p t M B N) (x : Tide p t), stays M x →
    ∀ l : Ear p →+ ℂ, Records K (fun n => l (b P x n))

theorem stage [Lantern] (p : Primes) (t : Primes → ℤ_[p]) (M B N)
    (ha : ∀ q : Primes, B < q.val → ¬ q.val ∣ M) (hN : 0 < N) :
    ∃ K, 0 < K ∧ Stage p t M B N K := by
  obtain ⟨K,hK,T⟩ := tiles_modular N hN
  refine ⟨K,hK, ?_⟩
  intro P x hx l
  refine T (fun z => l (P.weight z ∘ₗ x)) ?_ ?_ _ ?_
  · intro z hz
    push Not at hz
    rw [P.vanish z hz, LinearMap.zero_comp, map_zero]
  · intro z w h
    exact congrArg l (LinearMap.ext fun a => P.periodic _ (hx a) h)
  · intro n
    have e : (if 2 ∣ n then b P x (n/2) else 0) =
        ∑ z ∈ tiles n, sign z • (P.weight z ∘ₗ x) := by
      apply LinearMap.ext; intro a
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [← P.expand _ (fun q hq => (hx a).sph (Level.full_of_not_dvd (ha q hq)))]
      split <;> rfl
    simpa only [apply_ite l,map_zero,map_sum,map_zsmul] using congrArg l e

variable {x y : Tide p t} {a : QL p}

theorem b_pitch (hq : B < q.val) (tx : ∀ i, Hec q (x i) = x (a*i) + y i)
    {l : Ear p →+ ℂ} (hl : Ear.LinearTest l) (n : ℕ) :
    (beam p).symm a * l (b P x n) + l (b P y n) = l (b P x (q.val*n)) +
      if q.val ∣ n then q.val • l (b P x (n/q.val)) else 0 := by
  have e : Ear.pull a (b P x n) + b P y n = b P x (q.val*n) +
      if q.val ∣ n then q.val • b P x (n/q.val) else 0 := by
    apply LinearMap.ext; intro i
    simp only [LinearMap.add_apply, Ear.pull_apply, b, LinearMap.comp_apply, ← map_add, ← tx]
    rw [P.hecke q hq]
    split <;> rfl
  simpa only [map_add,apply_ite l,map_zero,map_nsmul,hl a] using congrArg l e

open Music

theorem washed [NeZero K] (h : Stage p t M B N K)
    (hx : stays M x) (hy : stays M y)
    (hq : B < q.val) (c : Crisp K q)
    (tx : ∀ i, Hec q (x i) = x (a*i) + y i) (ty : ∀ i, Hec q (y i) = y (a*i))
    (hr : B < r.val) (ha : ¬ r.val ∣ K) (hm : r.val ≡ 1 [MOD K]) (i) :
    P.b 1 (Hec r (y i) - (r.val+1 : ℕ) • y i) = 0 := by
  have e : b P y r.val - (r.val+1 : ℕ) • b P y 1 = 0 := by
    refine Ear.test _ fun l hl => ?_
    rw [map_sub, map_nsmul, sub_eq_zero]
    refine rinse_jordan (h P _ hx l) (h P _ hy l) c ha hm (b_pitch P hq tx hl) (fun n => ?_)
    have z : b P 0 n = 0 := LinearMap.comp_zero _
    simpa only [z,map_zero,add_zero] using
      (b_pitch P hq (x := y) (a := a) (y := 0) (by simpa) hl n)
  rw [map_sub, map_nsmul, P.hecke r hr, mul_one, ite_eq_right r.prop.not_dvd_one, add_zero]
  exact LinearMap.congr_fun e i

end Gliss
end OAI.NumberTheory.RankCircuits.XL.Classic
