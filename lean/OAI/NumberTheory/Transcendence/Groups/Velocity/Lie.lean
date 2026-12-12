module

public import OAI.NumberTheory.Transcendence.Groups.Velocity.Defs
public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
import OAI.NumberTheory.Transcendence.Groups.Tangent.Field
import OAI.NumberTheory.Transcendence.Shared.FilterAverage

/-!
# Period genericity gives arbitrary Lie algebra velocities

Simultaneously on many comparison systems, as long as compatible with sums!
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {X : RSys K I n}

variable (K) in
private def entry (s : Set (GL n ℂ)) (i j : n) : rcoords K s :=
  (regular_subtype_val.units_val.matrix_apply i j).rcoord (by
    intro σ hσ x y h
    rfl)

theorem Generic.velocity_mem (h : X.Generic) (hK : K ≤ qbar) (D : CDer) :
    X.velocity D ∈ lieOf X.group := by
  let p : X.torsor := ⟨X.P, X.P_mem_torsor⟩
  have hd : DefinedOver K X.torsor := h ▸ definedOver_zClosureOver
  obtain ⟨v,hv⟩ := hd.exists_tangent p (D.over (fun a => D.eq_zero_qbar (hK a.property)))
  have hh : v.deriv (fun x => x.val.val) = X.P.val.map D := by
    ext i j
    rw [v.deriv_matrix_apply regular_subtype_val.units_val]
    exact hv (entry K X.torsor i j)
  rw [velocity_eq, ← hh,
    ← v.deriv_const_mul regular_subtype_val.units_val.vMatrix]
  exact deriv_mem_lieOf (regular_const.mul regular_subtype_val)
    (fun x => (X.mem_torsor).mp x.property) (inv_mul_cancel _) v

theorem Generic.exists_velocity (h : X.Generic) {a : Matrix n n ℂ} (ha : a ∈ lieOf X.group) :
    ∃ D : CDer, X.velocity D = a := by
  let p : X.torsor := ⟨X.P, X.P_mem_torsor⟩
  have hd : DefinedOver K X.torsor := h ▸ definedOver_zClosureOver
  have hi : Function.Injective (rpoint K p) := hd.injective_rpoint_iff.mpr (le_of_eq h.symm)
  obtain ⟨v,rfl⟩ := ha
  let f : X.group → X.torsor := fun x => ⟨X.P * x.val, (X.P_mul_mem_torsor _).mpr x.property⟩
  have hf : Regular f := (regular_const.mul regular_subtype_val).subtype_mk _
  have hfp : f 1 = p := Subtype.ext (mul_one _)
  obtain ⟨d,hd⟩ := (hf.dmapTo hfp v).exists_field_derivation hi
  refine ⟨d.restrictScalars ℚ, ?_⟩
  have hh : X.P.val.map (d.restrictScalars ℚ) = X.P.val * tangentMat _ v := calc
    _ = (hf.dmapTo hfp v).deriv (fun x => x.val.val) := by
      ext i j
      rw [ZTangent.deriv_matrix_apply _ regular_subtype_val.units_val]
      exact hd (entry K X.torsor i j)
    _ = _ := by
      rw [v.dmapTo_deriv _ _ regular_subtype_val.units_val.vMatrix]
      exact v.deriv_const_mul regular_subtype_val.units_val.vMatrix _
  rw [velocity_eq, hh, ← mul_assoc, Units.inv_mul, one_mul]

open Filter

private structure Problem
    (rel : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ → Prop) where
  n : FI
  X : RSys K I n
  a : Matrix n n ℂ
  h : rel X a

/-- Simultaneous realization of prescribed velocities. One can e.g. index systems
by auxiliary data: `rel X a` if a certain prescription arises. -/
theorem simultaneous_velocity
    (rel : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ → Prop)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} {a b}, rel X a → rel Y b →
      rel (X.sum Y) (fromBlocks a 0 0 b))
    (hv : ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n} {a}, rel X a → ∃ D, X.velocity D = a) :
    ∃ D : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n} {a}, rel X a → X.velocity D = a := by
  let F (t : Problem rel) := 𝓟 {D | t.X.velocity D = t.a}
  have : (⨅ t, F t).NeBot := by
    refine iInf_neBot_of_directed ?_ (fun t => principal_neBot_iff.mpr (hv t.h))
    intro s t
    refine ⟨⟨.of _, _, _, hs s.h t.h⟩, principal_mono.mpr ?_, principal_mono.mpr ?_⟩
    · intro D h
      exact congrArg toBlocks₁₁ ((velocity_sum s.X t.X D).symm.trans h)
    · intro D h
      exact congrArg toBlocks₂₂ ((velocity_sum s.X t.X D).symm.trans h)
  refine ⟨CDer.combine (filterAverage (⨅ t, F t) ℂ) id, ?_⟩
  intro n _ _ X a h
  ext i j
  rw [velocity_combine]
  apply filterAverage_eq
  have hh : ∀ᶠ D in (⨅ t, F t), X.velocity D = a :=
    le_principal_iff.mp (iInf_le F ⟨.of _, _, _, h⟩)
  exact hh.mono fun D he => congrFun (congrFun he i) j

namespace Pred.IsGeneric

variable {p : Pred K I}

theorem exists_velocity (hp : p.IsGeneric)
    (W : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m}, p X → p Y →
      W (X.sum Y) = fromBlocks (W X) 0 0 (W Y))
    (hv : ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n}, p X → W X ∈ lieOf X.group) :
    ∃ D : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n}, p X → X.velocity D = W X := by
  refine (simultaneous_velocity (fun X a => p X ∧ W X = a) ?_ ?_).imp
    (fun D hD _ _ _ _ h => hD ⟨h,rfl⟩)
  · rintro n m _ _ _ _ X Y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
    exact ⟨hp.sum hx hy, hs hx hy⟩
  · rintro n _ _ X _ ⟨hx,rfl⟩
    exact (hp.generic hx).exists_velocity (hv hx)

/-- Simultaneously conjugate velocities by any generator. -/
theorem velocity_conj_gen (hp : p.IsGeneric) (i : Gen K I) (D : CDer) :
    ∃ E : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n}, p X →
      X.velocity E = (X.gen i).val * X.velocity D * ((X.gen i)⁻¹).val := by
  refine hp.exists_velocity
    (fun X => (X.gen i).val * X.velocity D * ((X.gen i)⁻¹).val) ?_ ?_
  · intro n m _ _ _ _ X Y _ _
    rw [sum_gen, velocity_sum, ← map_inv, glSum_val, glSum_val]
    simp [fromBlocks_multiply]
  · intro n _ _ X hx
    exact conj_mem_lieOf (X.gen_mem_group i) ((hp.generic hx).velocity_mem hp.alg D)

theorem velocity_conj_T (hp : p.IsGeneric) (i : I) (D : CDer) :
    ∃ E : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n}, p X →
      X.velocity E = (X.T i).val * X.velocity D * ((X.T i)⁻¹).val :=
  hp.velocity_conj_gen (.inl i) D

theorem velocity_conj_jump (hp : p.IsGeneric) {σ : GalC} (hσ : Fixes σ K) (D : CDer) :
    ∃ E : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n}, p X →
      X.velocity E = (X.jump σ).val * X.velocity D * ((X.jump σ)⁻¹).val :=
  hp.velocity_conj_gen (.inr ⟨σ,hσ⟩) D

theorem velocity_bracket (hp : p.IsGeneric) (D E : CDer) :
    ∃ F : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n}, p X →
      X.velocity F = ⁅X.velocity D, X.velocity E⁆ := by
  refine hp.exists_velocity (fun X => ⁅X.velocity D, X.velocity E⁆) ?_ ?_
  · intro n m _ _ _ _ X Y _ _
    simp only [LieRing.of_associative_ring_bracket, velocity_sum,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext (_|_) (_|_) <;> simp
  · intro n _ _ X hx
    exact LieSubalgebra.lie_mem _ ((hp.generic hx).velocity_mem hp.alg _)
      ((hp.generic hx).velocity_mem hp.alg _)

end Pred.IsGeneric

end OAI.NumberTheory.Transcendence.Groups.RSys
