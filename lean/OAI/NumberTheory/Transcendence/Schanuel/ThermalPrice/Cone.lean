module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Transform
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Eigenvector

/-!
## The cone for multiplicative extraction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

/-- Cone of prices in 1/w units. -/
@[mk_iff]
structure Admits (v : Profile) (c : LocalIndex K) (t w : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  nn (s) : 0 ≤ p s
  zero : p 0 = 0
  plus {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x y : X → K) :
    p (planeTensor L (x + y)) ≤ p (planeTensor L x) + p (planeTensor L y)
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : Transform v c t L x N y d) :
    p (planeTensor N y) ≤ d ^ w⁻¹ * p (planeTensor L x)

namespace Admits
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {p q : PlaneTensor K → ℝ}

lemma add (hp : Admits v c t w p) (hq : Admits v c t w q) : Admits v c t w (p + q) where
  nn _ := add_nonneg (hp.nn _) (hq.nn _)
  zero := by simp [hp.zero, hq.zero]
  plus L x y := by
    simp only [Pi.add_apply]
    exact (add_le_add (hp.plus ..) (hq.plus ..)).trans (add_add_add_comm ..).le
  pay h := by
    simp only [Pi.add_apply, mul_add]
    exact add_le_add (hp.pay h) (hq.pay h)

lemma smul (hp : Admits v c t w p) (a : ℝ) (ha : 0 ≤ a) :
    Admits v c t w (a • p) where
  nn _ := mul_nonneg ha (hp.nn _)
  zero := by simp [hp.zero]
  plus L x y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp.plus ..) ha
  pay h := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hp.pay h) ha).trans (mul_left_comm ..).le

lemma shift (hp : Admits v c t w p) (s : PlaneTensor K) :
    Admits v c t w (p ∘ (· * s)) := by
  induction s using planeTensor_ind with
  | mk L z =>
    refine ⟨fun _ => hp.nn _, by simp [hp.zero], ?_, ?_⟩
    · intro X _ _ N x y
      simp only [Function.comp_apply, ← planeTensor_tmul,
        show tmul (x+y) z = tmul x z + tmul y z from funext fun _ => add_mul ..]
      exact hp.plus ..
    · intro X Y _ _ _ _ _ _ _ _ _ h
      exact hp.pay (h.right L z)

lemma closed (v : Profile) (c : LocalIndex K) (t w : ℝ) : IsClosed {p | Admits v c t w p} := by
  simp only [admits_iff, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_eq (continuous_apply _) continuous_const
  all_goals
    repeat' refine isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop

def cone (v : Profile) (c : LocalIndex K) (t w : ℝ) : Extract (PlaneTensor K) where
  ok := Admits v c t w
  e := 1
  act x y := y * x
  nonneg hp := hp.nn
  smul hp := hp.smul
  add hp hq := hp.add hq
  shift hp := hp.shift
  unit _ _ := congrArg _ (one_mul _)
  commute _ _ _ _ := congrArg _ (mul_right_comm ..)
  bound s := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => hp.pay (.upper _ _ _ _ _)⟩
  closed := closed ..

lemma find (hp : Admits v c t w p) (he : p 1 = 1) (s : PlaneTensor K) :
    ∃ q, Admits v c t w q ∧ q 1 = 1 ∧ (∀ x y, q (x*y) = q x * q y) ∧
      ∀ b, q s < b → ∀ᶠ n : ℕ in atTop, p (s ^ n) < b ^ n := by
  let E := cone v c t w
  obtain ⟨q,⟨hq,hu⟩,hm,h⟩ := E.find (p := p) ⟨hp,he⟩ s
  refine ⟨q,hq,hu, fun x y => (hm y x).trans (mul_comm ..), ?_⟩
  have iter (n) : (E.act s)^[n] E.e = s ^ n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; rfl
  simpa only [iter] using h

end Admits
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
