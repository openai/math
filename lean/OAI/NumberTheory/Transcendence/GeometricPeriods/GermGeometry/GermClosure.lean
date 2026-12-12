module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.Branches
public import OAI.NumberTheory.Transcendence.Basic

/-!
# The algebraic closure of a germ

In a parameterization of a marking chart of a Hall,
take the ideal of an arbitrary germ (in the affine
coordinate ring over algebraic numbers).
`locus` is the resulting closed set on the marking space.

Uses/adapts project throughout; intermediate-field base
change syntax after the base change constructions for iterated periods.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.GermClosure

open PeriodBounds.MarkedSystems Filter _root_.Topology
open scoped TensorProduct

variable (H : Hall)

theorem le : H.E ≤ qbar :=
  le_algebraicClosure ℚ ℂ H.E

abbrev alg : Algebra H.E qbar :=
  (IntermediateField.inclusion (le H)).toAlgebra

attribute [local instance] alg

/-- Affine algebra over algebraic numbers. -/
abbrev Bar := qbar ⊗[H.E] H.A

/-- Complex coordinate ring. -/
abbrev NightRing := ℂ ⊗[qbar] Bar H

def points : H.Pt ≃ₜ Sol (algebraMap qbar ℂ) (Bar H) :=
  (Sol.tensorHomeomorph (R := H.E) (σ := algebraMap qbar ℂ) (A := H.A)).symm

variable {H}

/-- Evaluation on `Bar`. -/
def light (b : H.Mark) : Sol (algebraMap qbar ℂ) (Bar H) :=
  points H (H.loc b)

theorem light_tmul (b : H.Mark) (c : qbar) (a : H.A) :
    light b (c ⊗ₜ[H.E] a) = (c : ℂ) * H.loc b a :=
  Sol.extendTensor_tmul (R := H.E) (σ := algebraMap qbar ℂ) (H.loc b) c a

/-- Complex-coordinate evaluation. -/
def shade (b : H.Mark) : Sol (RingHom.id ℂ) (NightRing H) :=
  Sol.tensorHomeomorph.symm (light b)

def nightMap (H : Hall) : Bar H →ₐ[qbar] NightRing H :=
  Algebra.TensorProduct.includeRight

theorem shade_map (b : H.Mark) (a : Bar H) :
    shade b (nightMap H a) = light b a :=
  congrArg (fun x : Sol (algebraMap qbar ℂ) (Bar H) => x a)
    (Sol.tensorHomeomorph.apply_symm_apply _)

def extended (I : Ideal (Bar H)) : Ideal (NightRing H) :=
  I.map (nightMap H)

def locus (I : Ideal (Bar H)) : Set H.Mark :=
  {b | ∀ a ∈ I, light b a = 0}

lemma desc (I : Ideal (Bar H)) (b : H.Mark) :
    b ∈ locus I ↔ extended I ≤ RingHom.ker (shade b) := by
  rw [extended, Ideal.map_le_iff_le_comap]
  simp [SetLike.le_def,
    RingHom.mem_ker,locus,shade_map]

variable {ι : Type} [Fintype ι] (p : (ι → ℂ) → H.Mark) (x : ι → ℂ) (s : Set (ι → ℂ))

/-- The ideal of the algebraic closure over algebraic numbers. -/
def equations : Ideal (Bar H) where
  carrier := {a | Inc x s {z | light (p z) a = 0}}
  zero_mem' := Eventually.of_forall fun z _ => map_zero (light (p z))
  add_mem' {a b} ha hb := by
    change ∀ᶠ z in 𝓝 x, z ∈ s → light (p z) _ = 0 at ha hb ⊢
    filter_upwards [ha,hb] with z a b m
    rw [map_add, a m, b m, add_zero]
  smul_mem' c a h := by
    change ∀ᶠ z in 𝓝 x, z ∈ s → light (p z) _ = 0 at h ⊢
    filter_upwards [h] with z a m
    rw [smul_eq_mul, map_mul, a m, mul_zero]

/-- Desired conclusions for algebraicity of a branch,
including field of definition of its Zariski closure. -/
structure Luster : Prop where
  petal : Petal x (p ⁻¹' locus (equations p x s))
  branch : Branch x s (p ⁻¹' locus (equations p x s))
  defines (a : NightRing H) :
    Inc x s {z | shade (p z) a = 0} ↔ a ∈ extended (equations p x s)

end OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.GermClosure
