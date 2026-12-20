module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt

/-!
## Scales for the finiteness proof

Adapted from and relying on `ShaFiniteness.Base`. Also see the credits in
`ShaFiniteness.lean`.

* A digit still ranges over r = X = 2^t values; h = log X.
* In dimension g the digit splits as g pieces with R = 2^i values each.
* On the other hand, we take P (the reference size for log p) **larger**
  relative to X, depending on g. We take the frequency scale f = X^60 / P,
  so Pf X^(-60) = 1 as in the earlier proof. This preserves the amount of
  slack in comparing fees to the gain for a switch.
  Meanwhile Pf^(1+1/g) stays under control.
* D, W, d are based on P as in the earlier proof. The torsion grid
  Γ ≃ (ℤ/Dℤ)^(2g) decomposes into more digits but still a number independent
  of the period.
* Y is a bucket for constants, allowed to grow very slowly, used for
  example in running a schedule made of copies of the digit decomposition.
* In the API `dim` denotes g; the name `g` denotes log|Γ| as before.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Filter

def stepsAux (dim : ℕ) := (100 * (1 + dim) * Param.B) * (2 * dim)

structure ParamV where
  base : Param
  dim : ℕ
  Y : ℕ
  i : ℕ
  dim_pos : 0 < dim
  t_eq' : base.t = i * dim
  y_big : Real.exp 1e100 ≤ Y
  y_small : (Y : ℝ) ≤ (base.t : ℝ) ^ (1e-8 : ℝ)
  steps_bound : stepsAux dim ≤ Y

def largeV (dim : ℕ) : Filter ParamV :=
  comap ParamV.Y atTop ⊓ principal {u | u.dim = dim}

namespace ParamV
export Param (a A C B C0 r0 pow2Aux)

variable (u : ParamV)

@[money_unfold] abbrev t := u.base.t
@[money_unfold] abbrev r := u.base.r
@[money_unfold] abbrev X := u.base.X
@[money_unfold] abbrev h := u.base.h
@[money_unfold] abbrev L := u.base.L

lemma t_big : Real.exp 1e100 ≤ u.t := u.base.t_big
lemma t_eq : u.t = u.i * u.dim := u.t_eq'
lemma t_pos : 0 < u.t := u.base.t_pos
lemma r_eq : u.r = 2 ^ u.t := u.base.r_eq
lemma r_pos : 0 < u.r := u.base.r_pos
lemma X_pos : 0 < u.X := u.base.X_pos
lemma h_pos : 0 < u.h := u.base.h_pos
lemma L_pos : 0 < u.L := u.base.L_pos

attribute [money_add Y] y_big y_small

lemma Y_pos : 0 < u.Y := by money

instance : NeZero u.dim := ⟨u.dim_pos.ne'⟩
instance : NeZero u.Y := ⟨u.Y_pos.ne'⟩

def stride := 100 * (1 + u.dim) * B
def steps := u.stride * (2 * u.dim)

lemma stride_pos : 0 < u.stride := by unfold stride; money
lemma steps_pos : 0 < u.steps := mul_pos u.stride_pos (by have := u.dim_pos; omega)
@[money_add steps] lemma steps_bounds : 1 ≤ u.steps ∧ u.steps ≤ u.Y :=
  ⟨u.steps_pos, u.steps_bound⟩

@[money_add stride] lemma stride_bounds : 1 ≤ u.stride ∧ u.stride ≤ u.Y := by
  refine ⟨u.stride_pos, le_trans ?_ u.steps_bounds.2⟩
  unfold steps
  exact Nat.le_mul_of_pos_right _ (by have := u.dim_pos; omega)

@[money_add dim] lemma dim_bounds : 1 ≤ u.dim ∧ u.dim ≤ u.Y := by
  refine ⟨u.dim_pos, le_trans ?_ u.steps_bounds.2⟩
  unfold steps
  exact le_trans (by omega : u.dim ≤ 2 * u.dim) (Nat.le_mul_of_pos_left _ u.stride_pos)

instance : NeZero u.stride := ⟨u.stride_pos.ne'⟩
instance : NeZero u.steps := ⟨u.steps_pos.ne'⟩

def R : ℕ := pow2Aux u.i
lemma R_eq : u.R = 2 ^ u.i := (pow2Aux _).2
lemma R_pos : 0 < u.R := by rw [R_eq]; exact Nat.two_pow_pos _
instance : NeZero u.R := ⟨u.R_pos.ne'⟩

lemma r_eq' : u.r = u.R ^ u.dim := by rw [r_eq, R_eq, t_eq, pow_mul]

lemma h_eq : u.h = u.dim * Real.log u.R := by
  change Real.log (u.r : ℝ) = _
  rw [u.r_eq', Nat.cast_pow, Real.log_pow]

@[money_add R] lemma R_bounds :
    u.L ^ (0.9 : ℝ) ≤ Real.log u.R ∧ u.R ≤ u.r ∧ 1 ≤ u.R := by
  refine ⟨?_, ?_, u.R_pos⟩
  · money only [u.h_eq]
  rw [u.r_eq']
  exact Nat.le_self_pow u.dim_pos.ne' _

def big : Param where
  t := u.t * (1 + u.dim)
  t_big := le_trans u.t_big (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by omega)))

def P : ℝ := u.big.P
lemma P_pos : 0 < u.P := u.big.P_pos
lemma big_r : u.big.r = u.r ^ (1 + u.dim) := by
  rw [Param.r_eq, u.r_eq, ← pow_mul]; rfl
lemma big_X : u.big.X = u.X ^ (1 + u.dim) := by
  rw [Param.X, u.big_r, Nat.cast_pow]; rfl
lemma P_eq : u.P = u.X ^ (100 * (1 + u.dim)) := by
  rw [P, Param.P, u.big_X, ← pow_mul, Nat.mul_comm]
lemma logP_eq : Real.log u.P = (1 + u.dim : ℝ) * u.L := by
  rw [u.P_eq, Real.log_pow]
  change _ = _ * (Real.log u.X * 100)
  push_cast
  ring

@[money_add P] lemma P_bounds :
    u.X ^ 100 ≤ u.P ∧ Real.log u.P ≤ u.L ^ (1.000001 : ℝ) := by
  constructor
  · rw [u.P_eq]
    exact pow_le_pow_right₀ (by money) (Nat.le_mul_of_pos_right _ (by omega))
  rw [u.logP_eq]
  money

@[money_unfold] def f : ℝ := u.X ^ 60 / u.P
lemma f_pos : 0 < u.f := by money

/-- The combination entering the height cost. -/
lemma height_factor :
    u.P * u.f ^ (1 + 1 / (u.dim : ℝ)) ≤ 1 := by
  rw [Real.rpow_add u.f_pos, Real.rpow_one, ← mul_assoc]
  have h : u.P * u.f = u.X ^ 60 := by
    unfold f; field_simp [u.P_pos.ne']
  rw [h]
  apply le_of_pow_le_pow_left₀ u.dim_pos.ne' (by norm_num)
  rw [one_pow, mul_pow, ← Real.rpow_mul_natCast u.f_pos.le]
  rw [one_div, inv_mul_cancel₀ (by exact_mod_cast u.dim_pos.ne'), Real.rpow_one]
  unfold f
  rw [← mul_div_assoc, div_le_iff₀ u.P_pos, one_mul, u.P_eq, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by money) (by omega)

def D : ℕ := u.big.D
lemma D_eq : u.D = u.r ^ u.stride := by
  rw [D, Param.D_eq, u.big_r, ← pow_mul]
  rw [stride, Nat.mul_left_comm, Nat.mul_assoc]
lemma D_dyadic : u.D = 2 ^ (u.stride * u.t) := by
  rw [u.D_eq, u.r_eq, ← pow_mul, Nat.mul_comm]
lemma D_pos : 0 < u.D := u.big.D_pos
instance : NeZero u.D := ⟨u.D_pos.ne'⟩

@[money_add D] lemma D_real : (u.D : ℝ) = u.P ^ B := by
  rw [D, Param.D_real, P, Param.P, ← pow_mul]

def d : ℕ := u.big.d
lemma d_eq : u.d = u.big.r ^ 10000 := u.big.d_eq
lemma d_dyadic : u.d = 2 ^ (10000 * u.big.t) := u.big.d_dyadic
lemma d_pos : 0 < u.d := u.big.d_pos
instance : NeZero u.d := ⟨u.d_pos.ne'⟩

@[money_add d] lemma d_real : (u.d : ℝ) = u.P ^ 100 := by
  rw [d, Param.d_real, P, Param.P, ← pow_mul]

def W : ℕ := u.big.W
lemma W_eq : u.W = u.big.r ^ 6000100 := u.big.W_eq
lemma W_dyadic : u.W = 2 ^ (6000100 * u.big.t) := u.big.W_dyadic
lemma W_pos : 0 < u.W := u.big.W_pos
instance : NeZero u.W := ⟨u.W_pos.ne'⟩

@[money_add W] lemma W_real : (u.W : ℝ) = u.P ^ 60001 := by
  rw [W, Param.W_real, P, Param.P, ← pow_mul]

abbrev Γ := Fin (2 * u.dim) → ZMod u.D
abbrev Box := Fin u.d → Fin u.W

lemma card_Γ : Nat.card u.Γ = u.D ^ (2 * u.dim) := by
  rw [Γ, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

def g := Real.log (Nat.card u.Γ)
@[money_add g] lemma g_eq : u.g = (u.steps : ℝ) * u.h := by
  rw [g, u.card_Γ, u.D_eq, ← pow_mul, Nat.cast_pow, Real.log_pow]
  rfl

lemma g_pos : 0 < u.g := by money

end ParamV

variable {u : ParamV}

def IsEdgeV (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tagV (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horizV (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i

namespace ParamV

variable {g₀ : ℕ}

lemma tendsto_Y : Tendsto Y (largeV g₀) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma tendsto_t : Tendsto t (largeV g₀) atTop :=
  tendsto_atTop_mono (fun u => show u.Y ≤ u.t by money) tendsto_Y

lemma tendsto_base : Tendsto base (largeV g₀) large :=
  tendsto_comap_iff.mpr tendsto_t

lemma tendsto_big : Tendsto big (largeV g₀) large :=
  tendsto_comap_iff.mpr (tendsto_atTop_mono (fun u =>
    show u.t ≤ u.t * (1 + u.dim) from Nat.le_mul_of_pos_right _ (by omega)) tendsto_t)

lemma eventually_dim : ∀ᶠ u in largeV g₀, u.dim = g₀ :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

lemma tendsto_r : Tendsto r (largeV g₀) atTop := Param.tendsto_r.comp tendsto_base
lemma tendsto_X : Tendsto X (largeV g₀) atTop := Param.tendsto_X.comp tendsto_base
lemma tendsto_h : Tendsto h (largeV g₀) atTop := Param.tendsto_h.comp tendsto_base
lemma tendsto_L : Tendsto L (largeV g₀) atTop := Param.tendsto_L.comp tendsto_base
lemma tendsto_P : Tendsto P (largeV g₀) atTop := Param.tendsto_P.comp tendsto_big

lemma realize {p : ParamV → Prop} (hd : 0 < g₀) (h : ∀ᶠ u in largeV g₀, p u) :
    ∀ᶠ i in atTop, ∃ u : ParamV, u.i = i ∧ u.dim = g₀ ∧ p u := by
  have eY : ∀ᶠ y : ℕ in atTop, Real.exp 1e100 ≤ y :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  rw [largeV, eventually_inf_principal, eventually_comap] at h
  obtain ⟨y, hy, hyb, hyc⟩ :=
    (h.and (eY.and (eventually_ge_atTop (stepsAux g₀)))).exists
  have hbow : ∀ᶠ i : ℕ in atTop,
      Real.exp 1e100 ≤ ((i * g₀ : ℕ) : ℝ) ∧
      (y : ℝ) ≤ ((i * g₀ : ℕ) : ℝ) ^ (1e-8 : ℝ) := by
    filter_upwards [eY, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((y : ℝ) ^ 100000000))] with i hib hiy
    constructor <;> money only [hyb, hib, hd, hiy]
  filter_upwards [hbow] with i hi
  let u : ParamV := ⟨⟨_, hi.1⟩, g₀, y, i, hd, rfl, hyb, hi.2, hyc⟩
  exact ⟨u, rfl, rfl, hy u rfl rfl⟩

end ParamV
end OAI.NumberTheory.ShaFiniteness
