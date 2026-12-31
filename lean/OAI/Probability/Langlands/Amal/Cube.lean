module

public import OAI.Probability.Langlands.Amal.Clean
public import Mathlib.Topology.UnitInterval

/-!
# Cube of rank laws
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

variable {E D : Type} [Monoid E] [Monoid D] {A : Ac.{0}} [Abel A] [Measured A]

structure Cube (E : Type) [Monoid E] (A : Ac.{0}) [Abel A] [Measured A] where
  val : Test E A → unitInterval

instance : TopologicalSpace (Cube E A) := .induced Cube.val inferInstance

def Cube.homeo : Cube E A ≃ₜ (Test E A → unitInterval) where
  toFun := Cube.val
  invFun := Cube.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space (Cube E A) := Cube.homeo.symm.t2Space
instance : CompactSpace (Cube E A) := Cube.homeo.symm.compactSpace

def obs (t : Test E A) (z : Cube E A) : ℝ := z.val t

theorem obs_nonneg (t : Test E A) (z : Cube E A) : 0 ≤ obs t z := (z.val t).property.1
theorem obs_le_one (t : Test E A) (z : Cube E A) : obs t z ≤ 1 := (z.val t).property.2

theorem cube_ext {x y : Cube E A} (h : ∀ t, obs t x = obs t y) : x = y :=
  Cube.homeo.injective (funext fun t => Subtype.ext (h t))

@[fun_prop] theorem continuous_obs (t : Test E A) : Continuous (obs t) :=
  continuous_subtype_val.comp ((continuous_apply t).comp Cube.homeo.continuous)

namespace Env

variable [Tensor A] (W : World A) (T : Env E W.B)

def law : Cube E A :=
  ⟨fun t => ⟨T.rk W t.f / T.mass,
    div_nonneg (T.rk_nonneg W _) T.mass_nonneg,
    div_le_one_of_le₀ (T.rk_test_le W t) T.mass_nonneg⟩⟩

theorem rk_obs (t : Test E A) : T.rk W t.f = obs t (T.law W) * T.mass := by
  rcases T.mass_nonneg.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact ((T.rk_test_le W t).trans_eq h.symm).antisymm (T.rk_nonneg W _)
  · exact (div_mul_cancel₀ _ h.ne').symm

theorem obs_law (h : T.mass = 1) (t : Test E A) :
    obs t (T.law W) = T.rk W t.f := by rw [T.rk_obs W, h, mul_one]

theorem normalize [AllLengths A] (h : 0 < T.mass) :
    ∃ R : Env E W.B, R.mass = 1 ∧ R.law W = T.law W := by
  obtain ⟨p,hp⟩ := AllLengths.exists_len (C := A) T.mass⁻¹ (inv_nonneg.mpr h.le)
  have hp' : len W.B (W.j p) = T.mass⁻¹ := (W.scales.len_eq p).trans hp
  have hm : (T.right (W.j p)).mass = 1 := by rw [mass_right, hp', mul_inv_cancel₀ h.ne']
  refine ⟨_, hm, cube_ext (fun t => ?_)⟩
  rw [obs_law W _ hm, rk_right, hp', ← div_eq_mul_inv]
  rfl

end Env

/-- Agreement on the cube of normalized laws. -/
theorem rk_eq_of_law [Tensor A] [TensorMeasured A] [AllLengths A]
    {V W : World A} {T : Env E V.B} {R : Env E W.B}
    (h : T.law V = R.law W) (hm : T.mass = R.mass)
    {X Y : A} (f : Arr E X Y) :
    T.rk V f = R.rk W f := by
  obtain ⟨t,c,ht⟩ := exists_test f
  rw [ht, ht, T.rk_obs V, R.rk_obs W, h, hm]

end OAI.Probability.Langlands.Amal
