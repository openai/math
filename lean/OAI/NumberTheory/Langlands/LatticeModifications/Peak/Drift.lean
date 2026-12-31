module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Aperture drift

The year in a peak tester is an outer index followed by a wheel year.
We let the actual aperture yaw vary infinitesimally, so that a movement
(or equivalence!) may take place into one of these nearby yaws. This is
critical for generating enough cells of the tester.

The sequence is *outer* only. Thus while fixing apertures for pressure
tests inside each wheel, we allow outer diagonal arguments.
`Drift`: real limit, useful for intermediate claims. `Sway`: rational limit,
intended yaw.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Filter
open scoped Topology

variable {T : Type*}

def finiteDrift (U : UFrame T) : AddSubgroup (T → ℚ) where
  carrier := {f | ∃ r : ℝ, Tendsto (fun t => (f t : ℝ)) U.f (𝓝 r)}
  add_mem' := by
    rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by simpa only [Pi.add_apply, Rat.cast_add] using hx.add hy⟩
  neg_mem' := by
    rintro _ ⟨x,hx⟩
    exact ⟨-x, by simpa only [Pi.neg_apply,Rat.cast_neg] using hx.neg⟩
  zero_mem' := ⟨0, by simp only [Pi.zero_apply,Rat.cast_zero]; exact tendsto_const_nhds⟩

abbrev Drift (U : UFrame T) := (finiteDrift U : Type _)

namespace Drift
variable {U : UFrame T}

abbrev seq (a : Drift U) : T → ℚ := a.1

lemma ex (a : Drift U) : ∃ r : ℝ, Tendsto (fun t => (a.seq t : ℝ)) U.f (𝓝 r) :=
  a.2

def limitHom (U : UFrame T) : Drift U →+ ℝ where
  toFun a := a.ex.choose
  map_zero' := by
    apply tendsto_nhds_unique ((ex (U:=U) 0).choose_spec)
    change Tendsto (fun _ => ((0 : ℚ) : ℝ)) _ _
    simp only [Rat.cast_zero]
    exact tendsto_const_nhds
  map_add' a b := by
    apply tendsto_nhds_unique ((ex (a+b)).choose_spec)
    change Tendsto (fun t => ((a.seq t + b.seq t : ℚ) : ℝ)) _ _
    simp only [Rat.cast_add]
    exact a.ex.choose_spec.add b.ex.choose_spec

lemma tendsto (a : Drift U) :
    Tendsto (fun t => (a.seq t : ℝ)) U.f (𝓝 (limitHom _ a)) :=
  a.ex.choose_spec

@[simp] theorem seq_add (a b : Drift U) : seq (a+b) = a.seq + b.seq := rfl
@[simp] theorem seq_zero : seq (U:=U) 0 = 0 := rfl
@[simp] theorem seq_neg (a : Drift U) : seq (-a) = -a.seq := rfl

def ratLimit (U : UFrame T) : AddSubgroup (Drift U) where
  carrier := {a | ∃ q : ℚ, limitHom _ a = q}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩; exact ⟨x+y,by simp [hx,hy]⟩
  neg_mem' := by rintro _ ⟨x,hx⟩; exact ⟨-x,by simp [hx]⟩

end Drift

abbrev Sway (U : UFrame T) := (Drift.ratLimit U : Type _)

namespace Sway
variable {U : UFrame T}

abbrev drift (a : Sway U) : Drift U := a.1
abbrev seq (a : Sway U) := a.drift.seq

lemma ex (a : Sway U) : ∃ q : ℚ, Drift.limitHom _ a.drift = q := a.2

def limitHom (U : UFrame T) : Sway U →+ ℚ where
  toFun a := a.ex.choose
  map_zero' := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_zero, ← (ex (U:=U) 0).choose_spec]
    exact map_zero (Drift.limitHom _)

  map_add' a b := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_add, ← a.ex.choose_spec, ← b.ex.choose_spec,
        ← (ex (a+b)).choose_spec]
    exact map_add _ a.drift b.drift

@[simp] theorem limit_drift (a : Sway U) :
    Drift.limitHom _ a.drift = limitHom _ a := a.ex.choose_spec

def of (U : UFrame T) (f : T → ℚ) (q : ℚ)
    (h : Tendsto (fun t => (f t : ℝ)) U.f (𝓝 q)) : Sway U :=
  let a : Drift U := ⟨f, q, h⟩
  ⟨a,q,tendsto_nhds_unique a.tendsto h⟩

@[simp] theorem limit_of (f : T → ℚ) (q : ℚ) (h) :
    limitHom _ (of U f q h) = q := by
  apply Rat.cast_injective (α:=ℝ)
  rw [← limit_drift]
  exact tendsto_nhds_unique (Drift.tendsto _) h

def const (U : UFrame T) : ℚ →+ Sway U where
  toFun q := of U (fun _ => q) q tendsto_const_nhds
  map_zero' := by apply Subtype.ext; apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl

@[simp] theorem limit_const (q : ℚ) : limitHom _ (const U q) = q :=
  limit_of _ _ tendsto_const_nhds

end Sway

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
