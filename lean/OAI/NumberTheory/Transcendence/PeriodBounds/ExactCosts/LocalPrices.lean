module

public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PadicInstance
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Metrizability
import Mathlib.Algebra.AlgebraicCard
import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-!
## Warm price interface at a rational place
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open MeasureTheory Arith TopologicalSpace
attribute [local instance] Arith.primes_fact

abbrev RPlace := Option Nat.Primes

/-- Warm prices over a completed algebraic closure. -/
abbrev Warm (v : RPlace) (t : ℝ) : Type 1 :=
  match v with
  | none => Thermal t
  | some p => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p.val] t

scoped instance (t : ℝ) : MeasurableSpace (Thermal t) := borel _
scoped instance (t : ℝ) : BorelSpace (Thermal t) := ⟨rfl⟩
scoped instance (F : Type) [Field F] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] (t : ℝ) :
    MeasurableSpace (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t) := borel _
scoped instance (F : Type) [Field F] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] (t : ℝ) :
    BorelSpace (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t) := ⟨rfl⟩

section
variable (v : RPlace) (t : ℝ)
instance : TopologicalSpace (Warm v t) := by cases v <;> infer_instance
instance : MeasurableSpace (Warm v t) := borel _
instance : BorelSpace (Warm v t) := ⟨rfl⟩
instance : CompactSpace (Warm v t) := by cases v <;> infer_instance
instance : T2Space (Warm v t) := by cases v <;> infer_instance
instance : Small.{0} (Warm v t) := by cases v <;> infer_instance
end

scoped instance (p : ℕ) [Fact p.Prime] : SeparableSpace ℂ_[p] := by
  let j : qbar →+* ℂ_[p] := (IsAlgClosed.lift (R := ℚ)).toRingHom
  -- As e.g. PeriodRelations.P7.ModPairDisk
  have : Countable qbar := show (qbar : Set ℂ).Countable from
    (Algebraic.countable ℚ ℂ).mono (fun _ h => mem_algebraicClosure_iff.mp h)
  exact ⟨Set.range j, Set.countable_range j, Local.denseRange_qbar_cp j⟩

scoped instance (v : RPlace) : SeparableSpace (completedAt v) := by
  cases v <;> infer_instance

instance (v : RPlace) (t : ℝ) : SecondCountableTopology (Warm v t) := by
  cases v <;> infer_instance

namespace Warm
variable {v : RPlace} {t : ℝ} (P : Warm v t)
    {X : Type} [Finite X] [Nonempty X]

def ρ (L : Layout Plane X) (x : X → completedAt v) : ℝ :=
  match v with
  | none => Thermal.ρ P L x
  | some _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ρ P L x

def log (L : Layout Plane X) (x : X → completedAt v) : ℝ :=
  Real.log (P.ρ L x)

def translate (z : Plane) : Warm v t :=
  match v with
  | none => Thermal.translate P z
  | some _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.translate P z

def scale {u : ℝ} (ht : 0 < t) (hu : 0 < u) : Warm v u :=
  let hb : u = u/t*t := (div_mul_cancel₀ _ ht.ne').symm
  match v with
  | none => Thermal.dilate P (div_pos hu ht) hb
  | some _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.dilate P (div_pos hu ht) hb

variable (L : Layout Plane X) {u : ℝ}

lemma nn (x) : 0 ≤ P.ρ L x := by
  cases v
  · exact Thermal.nonneg ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.nonneg ..

lemma pos {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  cases v
  · exact Thermal.pos _ _ hx
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.pos _ _ hx

lemma zero : P.ρ L 0 = 0 := by
  cases v
  · exact Thermal.zero ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.zero ..

lemma continuous_log (x) : Continuous (fun P : Warm v t => P.log L x) :=
  by
    cases v
    · exact Thermal.continuous_log ..
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_log ..

lemma continuous_ρ {I : Type*} [TopologicalSpace I] {f : I → Warm v t} {x : I → X → completedAt v}
    (h : Continuous f) (hx : Continuous x) :
    Continuous (fun i => (f i).ρ L (x i)) := by
  cases v
  · exact Thermal.continuous_ρ h L hx
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_ρ h L hx

lemma ext {P Q : Warm v t}
    (h : ∀ {Y : Type} [Finite Y] [Nonempty Y] (M : Layout Plane Y) y, P.ρ M y = Q.ρ M y) :
    P = Q := by
  cases v
  · exact Thermal.ext h
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ext h

lemma translate_ρ (z : Plane) (x) :
    (P.translate z).ρ L x = P.ρ (L.map (z + ·)) x := by
  cases v
  · exact Thermal.translate_ρ ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.translate_ρ ..

lemma scale_ρ (ht : 0 < t) (hu : 0 < u) (x) :
    (P.scale ht hu).ρ L x = P.ρ (L.map ((u/t)⁻¹ • ·)) x ^ (u/t) := by
  cases v <;> rfl

lemma scale_log (ht : 0 < t) (hu : 0 < u) (x) :
    (P.scale ht hu).log L x = u/t * P.log (L.map ((u/t)⁻¹ • ·)) x := by
  cases v
  · exact Thermal.dilate_log ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.dilate_log ..

lemma translate_scale (ht : 0 < t) (hu : 0 < u) (z : Plane) :
    (P.scale ht hu).translate z = (P.translate ((u/t)⁻¹ • z)).scale ht hu := by
  refine ext fun L x => ?_
  simp [scale_ρ,translate_ρ, ← Layout.map_comp, Function.comp_def, smul_add]

lemma continuous_translate (z : Plane) :
    Continuous (fun P : Warm v t => P.translate z) := by
  cases v
  · exact Thermal.continuous_translate ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_translate ..

lemma continuous_scale (ht : 0 < t) (hu : 0 < u) :
    Continuous (fun P : Warm v t => P.scale ht hu) := by
  cases v
  · exact Thermal.continuous_dilate ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_dilate ..

end Warm

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
