module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Intrinsic
public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KChar

/-! Recovery at finite places. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable (K) in
abbrev RZ := ZF K (.id ℚ)

/-- Nontrivial on the time kernel. -/
def Moving (X : URep.Class (RZ K)) : Prop :=
  ∃ z : RZ K, z.1 = 1 ∧ X.ρ z ≠ 1

/-- Extend trivially on pure time. -/
def extended (Y : URep.Class K) : URep.Class (RZ K) :=
  Y.comp ((KF.subtype K _).comp (.snd ..))

theorem simple_extended (Y : URep.Class K) :
    (extended Y).Simple ↔ Y.Simple :=
  Y.simple_comp_of_surjective _ fun k => ⟨(1, (KF.rational K _).symm k), rfl⟩

theorem moving_extended (Y : URep.Class K) (hs : Y.Simple) (hne : Y ≠ 1) :
    Moving (extended Y) := by
  by_contra! h
  unfold Moving at h
  push Not at h
  let y : UDual K := ⟨Y, hs⟩
  have hy : y.char = (Y.dim : ℂ) • (1 : UDual K).char := by
    funext k
    change Y.char k = _ * URep.Class.char 1 k
    rw [URep.Class.char_one, Pi.one_apply, mul_one]
    let z : RZ K := (1, (KF.rational K _).symm k)
    have : (extended Y).char z = (extended Y).dim :=
      (Kernel.rho_one_iff _ _).mp (h z rfl)
    rw [extended, URep.Class.char_comp, URep.Class.dim_comp] at this
    exact this
  apply UDual.linearIndependent_char.notMem_span y
  rw [hy]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, fun e => hne (congrArg Subtype.val (show 1 = y from e).symm), rfl⟩)

theorem exists_extended (X : URep.Class (RZ K)) (h : ∀ t, X.ρ (t, 1) = 1) :
    ∃ Y, extended Y = X := by
  let e := (KF.rational K (.id ℚ)).symm
  refine ⟨X.comp ((ContinuousMonoidHom.inr _ _).comp ⟨e.toMonoidHom, e.continuous⟩), ?_⟩
  apply URep.Class.char_injective
  funext z
  rw [extended, URep.Class.char_comp, URep.Class.char_comp]
  change (X.ρ (1, z.2)).trace = (X.ρ z).trace
  congr 1
  calc
    _ = X.ρ (z.1, 1) * X.ρ (1, z.2) := by rw [h, one_mul]
    _ = _ := by rw [← map_mul]; simp

theorem dim_extended (Y : URep.Class K) : (extended Y).dim = Y.dim :=
  URep.Class.dim_comp ..

variable [Stabilizers K]
  {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v)

open LocalWeil

def deligne : Set (RZ K) :=
  {z | z ∈ P.D ∧ z.1 = 1 ∧ ZF.gal K (.id ℚ) z = 1}

variable [FullLocal K]

/-- Two-dimensional Steinberg test. Here we use the geometric Euler trace.
This is recovered from cofinite/sparse traces by pres:recover. -/
structure Marks (X : URep.Class (RZ K)) : Prop where
  simple : X.Simple
  dim : X.dim = 2
  sees : ∃ z ∈ deligne P, X.ρ z ≠ 1
  trace : (X.dual.euler.roots v).sum = (v.q : ℂ) ^ (-(1:ℂ)/2)

theorem Marks.moving {X : URep.Class (RZ K)} (h : Marks P X) : Moving X := by
  obtain ⟨z, hz, h⟩ := h.sees
  exact ⟨z, hz.2.1, h⟩

variable [FullLocalBasic K] [GenuineWeil K]

structure FiniteRecovery : Prop where
  exists_detector : ∃ Y : URep.Class K, Y.Simple ∧ Y.dim = 2 ∧ Marks P (extended Y)
  kernel (X : URep.Class (RZ K)) (h : Marks P X) (z) :
    (z ∈ P.D ∧ X.ρ z = 1) ↔ ∃ w, P.genuineLocFin (w, 1) = z
  weil (X : URep.Class (RZ K)) (h : Marks P X) (w z) :
    P.genuineLocFin (w, 1) = z ↔
      z ∈ P.D ∧ X.ρ z = 1 ∧ ZF.gal K (.id ℚ) z = P.loc.galMap (toGalois _ w)
  image : deligne P = Set.range (fun u => P.genuineLocFin (1, u))
  inner (f : SU2 →ₜ* RZ K) (hinj : Function.Injective f)
    (him : Set.range f = deligne P) :
    ∃ a, IsNeutral K (.id ℚ) (P.genuineLocFin (1, a)) ∧
      ∀ u, f u = P.genuineLocFin (1, a * u * a⁻¹)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
