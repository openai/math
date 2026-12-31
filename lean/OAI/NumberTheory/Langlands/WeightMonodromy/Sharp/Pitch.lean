module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Talon
public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import Mathlib.Data.ZMod.Basic

/-!
# Cyclic phase
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

noncomputable section

open Filter Topology WeilDegree

variable {k : Type} [Field k] {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
variable {n m : ℕ}

def pitched (x : k) (i : ZMod n) : k := x ^ (3 ^ i.val : ℕ)

lemma pitched_nat {x : k} (hx : x ^ (3 ^ n : ℕ) = x) (d : ℕ) :
    pitched x (d : ZMod n) = x ^ (3 ^ d : ℕ) := by
  have hp : Function.Periodic (fun a : ℕ => x ^ (3 ^ a : ℕ)) n := by
    intro i
    dsimp only
    rw [pow_add, pow_mul', hx]
  rw [pitched, ZMod.val_natCast]
  exact hp.map_mod_nat d

lemma pitched_add [NeZero n] {x : k} (hx : x ^ (3 ^ n : ℕ) = x) (i : ZMod n) (d : ℕ) :
    pitched x (i + (d : ZMod n)) = pitched (x ^ (3 ^ d : ℕ)) i := by
  calc pitched x (i + (d : ZMod n))
    _ = pitched x ((i.val + d : ℕ) : ZMod n) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
    _ = _ := by rw [pitched_nat hx, pow_add, pow_mul', pitched]

variable (k W n m)

/-- A phase assignment for the cyclic shift representation: extra multiplier on
component `i` after acting by `g`. -/
structure Phase where
  c : W → ZMod n → k
  tors (g) (i) : c g i ^ m = 1
  pitched_eq (g) (i) : c g i = pitched (c g 0) i
  mul (g h) (i) : c (g * h) i = c g i * c h (i + (deg g : ZMod n))
  trivial : ∀ᶠ g in 𝓝 1, ∀ i, c g i = 1
  frob_one (i) : c (frob W) i = 1

def blank : Phase k W n m where
  c _ _ := 1
  tors _ _ := one_pow _
  pitched_eq _ _ := (one_pow _).symm
  mul _ _ _ := (one_mul _).symm
  trivial := Eventually.of_forall fun _ _ => rfl
  frob_one _ := rfl

variable {k W n m}

/-- Solving for a rescaling of the basis to remove the phase for one element
in degree `j`. -/
lemma Phase.rescale [IsAlgClosed k] (r : Phase k W n m) (h : Modulus n m) (g : W)
    (j : ℕ) (hj : 0 < j) (hj' : j < n) :
    ∃ u : ZMod n → k, (∀ i, u i ≠ 0) ∧
      ∀ i : ZMod n, u (i + j) = u i * r.c g i := by
  have : NeZero n := ⟨h.pos.ne'⟩
  obtain ⟨c, hc, hn, hcj⟩ := h.solve _ hj hj' _ (r.tors g 0)
  refine ⟨pitched c, fun i => pow_ne_zero _ hc, fun i => ?_⟩
  rw [pitched_add hn, hcj, mul_comm, r.pitched_eq g i]
  unfold pitched
  rw [mul_pow]
