module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.HeckeWeil.Money

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Filter

/-- We let `t` get arbitrarily large; the explicit lower bound is
just to make routine absorptions of constants automatic. -/
structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t

attribute [money_add Param.t] Param.t_big

def large : Filter Param := comap Param.t atTop

namespace Param

@[money_unfold] def a : ℕ := 200
@[money_unfold] def A : ℕ := 2000
@[money_unfold] def C : ℕ := 20000000
@[money_unfold] def B : ℕ := 200000000

/-- To keep huge natural number powers opaque. -/
opaque pow2Aux (n : ℕ) : { x : ℕ // x = 2 ^ n } := ⟨_, rfl⟩

def r (u : Param) : ℕ := pow2Aux u.t

@[money_add r] theorem r_eq (u : Param) : u.r = 2 ^ u.t := (pow2Aux _).2

@[money_unfold] def X (u : Param) : ℝ := u.r

@[money_unfold] def P (u : Param) : ℝ := u.X ^ 100

@[money_unfold] def h (u : Param) : ℝ := Real.log u.X

@[money_unfold] def L (u : Param) : ℝ := u.h * 100

variable (u : Param)

theorem t_pos : 0 < u.t := by money

theorem r_pos : 0 < u.r := by rw [r_eq]; exact Nat.two_pow_pos _

instance : NeZero u.r := ⟨u.r_pos.ne'⟩

def D (u : Param) : ℕ := pow2Aux ((100 * B) * u.t)

theorem D_dyadic : u.D = 2 ^ ((100 * B) * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `D_dyadic` or `D_real`
to avoid unification hazards. -/
theorem D_eq : u.D = u.r ^ (100 * B) := by
  rw [r_eq, ← pow_mul, D_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

@[money_add D] theorem D_real : (u.D : ℝ) = u.X ^ ((100 * B) : ℕ) := by
  rw [D_eq, Nat.cast_pow]
  rfl

theorem D_pos : 0 < u.D := by rw [D_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.D := ⟨u.D_pos.ne'⟩

def d (u : Param) : ℕ := pow2Aux (10000 * u.t)

theorem d_dyadic : u.d = 2 ^ (10000 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `d_dyadic` or `d_real`
to avoid unification hazards. -/
theorem d_eq : u.d = u.r ^ 10000 := by
  rw [r_eq, ← pow_mul, d_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

@[money_add d] theorem d_real : (u.d : ℝ) = u.X ^ (10000 : ℕ) := by
  rw [d_eq, Nat.cast_pow]
  rfl

theorem d_pos : 0 < u.d := by rw [d_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.d := ⟨u.d_pos.ne'⟩

def W (u : Param) : ℕ := pow2Aux (6000100 * u.t)

theorem W_dyadic : u.W = 2 ^ (6000100 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `W_dyadic` or `W_real`
to avoid unification hazards. -/
theorem W_eq : u.W = u.r ^ 6000100 := by
  rw [r_eq, ← pow_mul, W_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

@[money_add W] theorem W_real : (u.W : ℝ) = u.X ^ (6000100 : ℕ) := by
  rw [W_eq, Nat.cast_pow]
  rfl

theorem W_pos : 0 < u.W := by rw [W_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.W := ⟨u.W_pos.ne'⟩

abbrev Γ (u : Param) := ZMod u.D × ZMod u.D

abbrev Box (u : Param) := Fin u.d → Fin u.W

theorem card_Γ : Nat.card u.Γ = u.D ^ 2 := by
  rw [Γ, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, pow_two]

def g (u : Param) : ℝ := Real.log (Nat.card u.Γ)

@[money_add g] theorem g_eq : u.g = (200 * (B : ℝ)) * u.h := by
  rw [g, card_Γ, Nat.cast_pow, D_real, Real.log_pow, Real.log_pow, h]
  push_cast
  ring

theorem X_pos : 0 < u.X := by unfold X; exact_mod_cast u.r_pos

theorem P_pos : 0 < u.P := pow_pos u.X_pos _

theorem h_pos : 0 < u.h := by money

theorem L_pos : 0 < u.L := mul_pos u.h_pos (by norm_num)

theorem g_pos : 0 < u.g := by money

theorem tendsto_t : Tendsto t large atTop := tendsto_comap

theorem tendsto_r : Tendsto r large atTop := by
  rw [show r = (fun n : ℕ => 2 ^ n) ∘ t from funext r_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp tendsto_t

theorem tendsto_X : Tendsto X large atTop := tendsto_natCast_atTop_atTop.comp tendsto_r

theorem tendsto_h : Tendsto h large atTop := Real.tendsto_log_atTop.comp tendsto_X

theorem tendsto_P : Tendsto P large atTop :=
  (tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_X

theorem tendsto_L : Tendsto L large atTop :=
  tendsto_h.atTop_mul_const' (by norm_num)

end Param

variable {u : Param}

def IsEdge (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horiz (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i

end OAI.NumberTheory.ShaFiniteness
