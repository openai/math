module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Components
public import OAI.NumberTheory.RankCircuits.XL.Auto.Symbol
public import OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw

/-!
# Loops of symbols and parabolic characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open scoped OnePoint

variable {W : Type*} [AddCommGroup W]

namespace Paths

/-- Loop character (on a stabilizer). -/
def loop (f : Paths W) (γ : QG) : W := f ∞ (γ • ∞)

variable {f : Paths W} {γ : QG}

lemma invariant (h : γ • f = f) (x y : P) :
    f (γ • x) (γ • y) = f x y :=
  (congrArg (fun t : Paths W => t (γ • x) (γ • y)) h.symm).trans (shift_smul ..)

lemma at_shift (h : γ • f = f) (x y : P) :
    f x (γ • y) = f x y + f.loop γ := by
  rw [← f.join x ∞ (γ • y), ← f.join ∞ (γ • ∞) (γ • y),
    invariant h, ← f.join x ∞ y, loop]
  abel

lemma loop_eq (h : γ • f = f) (x : P) :
    f.loop γ = f x (γ • x) := by rw [at_shift h, self, zero_add]

lemma loop_mul (h : γ • f = f) (δ : QG) :
    f.loop (γ * δ) = f.loop γ + f.loop δ := by
  rw [loop,mul_smul,at_shift h,add_comm]
  rfl

lemma loop_vanishes (h : γ • f = f) (x : P) (e : γ • x = x) : f.loop γ = 0 := by
  rw [loop_eq h x,e,self]

lemma loop_par {N : ℕ} (h : ∀ γ ∈ GammaQ N, γ • f = f) :
    Par N f.loop where
  mul γ m δ _ := loop_mul (h γ m) δ
  vanishes γ m := loop_vanishes (h γ m)

lemma loop_shift (h : ∀ᶠ x in congrFilter, x • f = f) (γ : QG) :
    GermEq (fun x => f.loop (γ⁻¹ * x * γ)) (γ • f).loop := by
  have t : Tendsto (fun x => γ⁻¹ * x * γ) congrFilter congrFilter := by
    simpa using tendsto_conj_congr γ⁻¹
  filter_upwards [t.eventually h] with x hx
  rw [loop_eq hx (γ⁻¹ • ∞), loop, shift_apply, mul_smul, smul_inv_smul, mul_smul]

end Paths

lemma Sect.germ_stab {X : Type*} [MulAction QG X] (s : Sect X) (g : GA) :
    ∀ᶠ γ in congrFilter, γ • s g = s g := by
  have t : Tendsto (fun γ => irat γ * g) congrFilter (𝓝 g) := by
    simpa using tendsto_irat.mul_const g
  filter_upwards [t.eventually (s.locally g)] with γ h
  rwa [← Sect.equiv]

lemma symbol_par {N : ℕ} {s : Symb W}
    (h : Fixed (Level.full N) s) (k : KA) :
    Par N (fun γ => s (ig k) ∞ (γ • ∞)) :=
  Paths.loop_par (h.at_k k)

end OAI.NumberTheory.RankCircuits.XL.Auto
