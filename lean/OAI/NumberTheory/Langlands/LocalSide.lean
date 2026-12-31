module

public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.EulerData.Trace
public import OAI.NumberTheory.Langlands.Damping
public import OAI.NumberTheory.Langlands.LocalKernel
public import OAI.NumberTheory.Langlands.LocalFieldTime
public import OAI.NumberTheory.Langlands.HeckeUnitary
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.EulerData.ExplicitEuler

/-!
# Local half-distributions

Split off the discriminant term, leaving one contribution per place,
including the conductor term at each finite place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar
open _root_.NumberField Filter
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

section
variable [IsUltrametricDist K]

def primePiece (χ : LocalChar K) (h : ℝ → ℂ) (n : ℕ+) : ℂ :=
  let l := Real.log (resCard K)
  let t := (n : ℕ) * l
  ↑(l * Real.exp (-t / 2)) * (χ.roots.map (· ^ (n : ℕ))).sum * h t

def halfFinite (χ : LocalChar K) (h : ℝ → ℂ) : ℂ :=
  (∑' n, χ.primePiece h n) -
    ↑((χ.conductor : ℝ) * Real.log (resCard K)) / 2 * h 0

end

def halfArch [IsArch K] (χ : LocalChar K) (h : ℝ → ℂ) : ℂ :=
  (χ.shifts.map (fun μ => archDist μ h)).sum

variable {F : Type} [Field F] [NumberField F]

def halfLocal (v : Place F) : LocalChar v.Comp → (ℝ → ℂ) → ℂ :=
  match v with
  | .finite _ => halfFinite
  | .infinite _ => halfArch

def flipH (h : ℝ → ℂ) (x : ℝ) : ℂ := conj (h (-x))

def herm (l : (ℝ → ℂ) → ℂ) (h : ℝ → ℂ) : ℂ :=
  l h + conj (l (flipH h))

end OAI.NumberTheory.Langlands.LocalChar
namespace OAI.NumberTheory.Langlands.HeckeChar

open Langlands
open Langlands.LocalChar Filter _root_.NumberField
open scoped ComplexConjugate
variable {F : Type} [Field F] [NumberField F]
    (χ : HeckeChar F)

lemma primePiece_eq (v : FinPlace F) (n : ℕ+) (h : ℝ → ℂ) :
    (χ.localComponent v.toPlace).primePiece h n = χ.euler.primeTerm h (v,n) := by
  unfold primePiece
  rw [v.resCard_comp]
  rfl

def halfDisc (F : Type) [Field F] [NumberField F] (h : ℝ → ℂ) : ℂ :=
  -(Real.log |(discr F : ℝ)| : ℂ) / 2 * h 0

private lemma cond_sum :
    HasSum (fun v : FinPlace F =>
      ↑(((χ.localComponent v.toPlace).conductor : ℝ) * Real.log (resCard v.Comp)))
      (Real.log χ.conductorNorm : ℂ) := by
  classical
  let c := fun v : FinPlace F => (χ.localComponent v.toPlace).conductor
  have ev : ∀ᶠ v in cofinite, c v = 0 :=
    χ.eventually_unramified_finite.mono fun _ hv => (conductor_eq_zero _).mpr hv
  have f : (Function.support c).Finite := ev
  have zero v (h : v ∉ f.toFinset) : c v = 0 := by simpa using h
  have incl : Function.mulSupport (fun v : FinPlace F => v.q ^ c v) ⊆ ↑f.toFinset := by
    intro v hv
    by_contra h
    exact hv (by simp [zero v h])
  have e : Real.log χ.conductorNorm =
      ∑ v ∈ f.toFinset, (c v : ℝ) * Real.log (resCard v.Comp) := by
    rw [conductorNorm, finprod_eq_prod_of_mulSupport_subset _ incl, Nat.cast_prod, Real.log_prod]
    · exact Finset.sum_congr rfl fun v _ => by rw [Nat.cast_pow,Real.log_pow,v.resCard_comp]
    · intro v _
      exact (Nat.cast_pos.mpr (pow_pos v.q_pos _)).ne'
  rw [e,Complex.ofReal_sum]
  exact hasSum_sum_of_ne_finset_zero fun v h => by simp [show (χ.localComponent v.toPlace).conductor = 0 from zero v h]

lemma half_sum {h} (hh : HasCompactSupport h) :
    HasSum (fun v => halfLocal v (χ.localComponent v) h)
      (χ.euler.half h - halfDisc F h) := by
  have pr : HasSum (fun v : FinPlace F =>
      ∑' n, (χ.localComponent v.toPlace).primePiece h n) (∑' p, χ.euler.primeTerm h p) := by
    have s := χ.euler.summable_primeTerm_of_compact hh
    rw [s.tsum_prod]
    simp_rw [primePiece_eq]
    exact s.prod.hasSum
  have ar : HasSum (fun v : InfinitePlace F => (χ.localComponent v.toPlace).halfArch h)
      ((χ.euler.shifts.map (fun a => archDist a h)).sum) := by
    let m : Multiset ℂ →+ ℂ := {
      toFun := fun s => (s.map (fun a => archDist a h)).sum
      map_zero' := by simp
      map_add' := by intros; simp }
    change HasSum _ (m (∑ v, χ.euler.arch v))
    rw [map_sum]
    exact hasSum_fintype _
  have ne : |(discr F : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have id :
      χ.euler.half h - halfDisc F h =
        (∑' p, χ.euler.primeTerm h p) - Real.log χ.conductorNorm / 2 * h 0 +
          (χ.euler.shifts.map (fun a => archDist a h)).sum := by
    rw [EulerData.half, halfDisc, euler_conductor,
      Real.log_mul ne (Nat.cast_pos.mpr χ.conductorNorm_pos).ne',
      Complex.ofReal_add]
    ring
  rw [id, ← Place.equivSum.symm.hasSum_iff]
  exact HasSum.sum (pr.sub ((χ.cond_sum.div_const 2).mul_right (h 0))) ar

lemma herm_sum {h} (hh : HasCompactSupport h) :
    HasSum (fun v => herm (halfLocal v (χ.localComponent v)) h)
      (χ.euler.trace h - herm (halfDisc F) h) := by
  have hr : HasCompactSupport (flipH h) :=
    (hh.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero conj)
  have id :
      χ.euler.trace h - herm (halfDisc F) h = χ.euler.half h - halfDisc F h +
        conj (χ.euler.half (flipH h) - halfDisc F (flipH h)) := by
    rw [EulerData.trace, herm, map_sub]
    unfold flipH; ring
  rw [id]
  exact (χ.half_sum hh).add ((χ.half_sum hr).map conj (by fun_prop))

end OAI.NumberTheory.Langlands.HeckeChar

namespace OAI.NumberTheory.Langlands.LocalChar
open scoped ContDiff

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]

def KernelRule (n : ℕ) (l : LocalChar K → (ℝ → ℂ) → ℂ) : Prop :=
  ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
    Damping.Symbol (localKernel K)
      (fun x => h (localTime K x).toAdd)
      (fun η => herm (l (PontryaginDual.toUnits η)) h) n

/-- The two local calculations needed for the punctured wave formula. -/
structure KernelCalculus : Prop where
  finite [IsUltrametricDist K] : KernelRule K 1 halfFinite
  infinite [IsArch K] : KernelRule K 2 halfArch

end OAI.NumberTheory.Langlands.LocalChar
