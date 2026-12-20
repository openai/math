module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Spark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

variable {σ : G p →* F p}

/-- Continuous cocycle, normalized if possible. -/
structure Tip (σ : G p →* F p) (x : G p → F p) : Prop where
  cont : Continuous x
  law (g h) : x (g*h) = x g + σ g * x h
  pinned : σ (tau p) ≠ 1 → x (tau p) = 0

namespace Tip

variable {x y : G p → F p}

lemma zero (σ : G p →* F p) : Tip σ 0 where
  cont := continuous_const
  law g h := by simp
  pinned _ := rfl

lemma add (hx : Tip σ x) (hy : Tip σ y) : Tip σ (x+y) where
  cont := hx.cont.add hy.cont
  law g h := by simp only [Pi.add_apply,hx.law,hy.law]; ring
  pinned h := by rw [Pi.add_apply,hx.pinned h,hy.pinned h,add_zero]

lemma smul (a : F p) (hx : Tip σ x) : Tip σ (a • x) where
  cont := continuous_const.mul hx.cont
  law g h := by simp only [Pi.smul_apply,smul_eq_mul,hx.law]; ring
  pinned h := by rw [Pi.smul_apply,hx.pinned h,smul_zero]

lemma one (hx : Tip σ x) : x 1 = 0 := by
  simpa only [mul_one,map_one,one_mul,left_eq_add] using hx.law 1 1

lemma plain (hx : Tip 1 x) (g h) : x (g*h) = x g + x h := by rw [hx.law]; simp

lemma horizontal (hc : Continuous x) (hl : ∀ g h, x (g*h) = x g + x h) :
    Tip 1 x where
  cont := hc
  law g h := by simpa using hl g h
  pinned h := absurd rfl h

end Tip

lemma Tip.pow {x : G p → F p} (hx : Tip σ x) {g} (hg : σ g = 1) (n : ℕ) :
    x (g ^ n) = (n : F p) * x g := by
  induction n with
  | zero => simp [hx.one]
  | succ n ih => rw [pow_succ',hx.law,hg,ih,Nat.cast_succ]; ring

def tips (σ : G p →* F p) : Submodule (F p) (G p → F p) where
  carrier := {x | Tip σ x}
  add_mem' := Tip.add
  smul_mem' a := Tip.smul a
  zero_mem' := Tip.zero _

lemma isTip (x : tips σ) : Tip σ x.val := x.property

abbrev Idx := Fin 2

/-- A pair of probe points distinguishing normalized cocycles. -/
def Probes (σ : G p →* F p) (q : Idx → G p) : Prop :=
  ∀ x : G p → F p, Tip σ x → (∀ i, x (q i) = 0) → x = 0

def hitTip (σ : G p →* F p) (g : G p) : tips σ →ₗ[F p] F p :=
  (LinearMap.proj g).comp (tips σ).subtype

end OAI.NumberTheory.RankCircuits.XL.Pit
