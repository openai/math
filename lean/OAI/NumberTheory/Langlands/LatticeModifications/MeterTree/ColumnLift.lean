module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Geo
import OAI.NumberTheory.Langlands.LatticeModifications.PorticoMap
import OAI.NumberTheory.Langlands.Witt.Frame.FrameUnit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact inclusion from positive precision

If columns are included through a positive depth they may be made precisely included
by left translation trivial through that depth on *all* through-lattices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt Rates Digit

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z : Fr p ι} {q : ℚ} {d : ℝ}

local notation "K" => Tilt p (Cp p)
local notation "R" => FrameC p
local notation "A" => AinfC p

lemma columns_le {m : Matrix ι ι A} (h : x.val = y.val * m.map (algebraMap A R)) :
    columnsOf x ≤ columnsOf y := by
  rintro _ ⟨a, rfl⟩
  refine ⟨m *ᵥ a, ?_⟩
  rw [cols_apply, cols_apply, h, ← mulVec_mulVec]
  exact congrArg _ (funext fun i => RingHom.map_mulVec _ m a i)

private lemma twin_sub
    (h : (Ideal.Quotient.mk (ideal p d)).mapMatrix x.val =
         (Ideal.Quotient.mk (ideal p d)).mapMatrix y.val) :
    SubAt d x y := by
  have e : (Ideal.Quotient.mk (ideal p d)).mapMatrix ((y⁻¹ * x).val) =
      (Ideal.Quotient.mk (ideal p d)).mapMatrix 1 := by
    rw [Units.val_mul, map_mul, h, ← map_mul, ← Units.val_mul, inv_mul_cancel]; rfl
  intro i j
  have hi : (y⁻¹ * x).val i j - (1 : Matrix ι ι R) i j ∈ ideal p d :=
    Ideal.Quotient.eq.mp (congrFun (congrFun e i) j)
  simpa using (isInt_of_mem hi).add (intM_one i j)

lemma lift_columns (h : SubAt d x y) (hd : 0 < d) :
    ∃ g : Fr p ι, columnsOf (g * x) ≤ columnsOf y ∧
      ∀ z : Fr p ι, Like d (g * z) z := by
  choose m hm using h
  let M := (Matrix.of m).map (algebraMap A R)
  let r := Ideal.Quotient.mk (ideal p d)
  let ρ : Matrix ι ι R →+* _ := r.mapMatrix
  have e : ρ (y⁻¹ * x).val = ρ M :=
    Matrix.ext fun i j => Ideal.Quotient.eq.mpr (hm i j)
  have ed : r M.det = r (y⁻¹ * x).val.det := by
    rw [r.map_det, r.map_det]
    exact congrArg _ e.symm
  have un : IsUnit M := isUnit_iff_isUnit_det _ |>.mpr
    (Frame.isUnit_of_sub_mem (div_pos hd (logP_pos _)) (Ideal.Quotient.eq.mp ed)
      (Units.isUnit (GeneralLinearGroup.det (y⁻¹ * x))))
  refine ⟨y * un.unit * x⁻¹, ?_, ?_⟩
  · rw [mul_assoc, inv_mul_cancel, mul_one]
    exact columns_le (m := Matrix.of m) rfl
  intro z
  have et : ρ (y * un.unit * x⁻¹ * z).val = ρ z.val := by
    simp only [Units.val_mul, map_mul, IsUnit.unit_spec, ← e]
    simp only [← map_mul, ← Units.val_mul]
    simp
  exact ⟨twin_sub et, twin_sub et.symm⟩

/-- Left matrix action on column vectors. -/
def slide (x : Fr p ι) : (ι → R) →ₗ[A] (ι → R) :=
  x.val.mulVecLin.restrictScalars _

lemma slide_inj (x : Fr p ι) : Function.Injective (slide x) :=
  mulVec_injective_of_isUnit x.isUnit

lemma map_slide (x y : Fr p ι) :
    (columnsOf y).map (slide x) = columnsOf (x * y) := by
  have e : (slide x).comp (cols y.val) = cols (x * y).val := by
    apply LinearMap.ext
    intro v
    exact mulVec_mulVec _ _ _
  rw [columnsOf, ← LinearMap.range_comp, e]
  rfl

lemma Square.left {C H C' H' : Fr p ι} {a : ℚ} {r : ℕ}
    (h : Square a C H C' H' r d) (x : Fr p ι) :
    Square a (x * C) (x * H) (x * C') (x * H') r d := by
  rw [Square, ← map_slide, ← map_slide, ← map_slide, ← map_slide]
  refine Portico.map h _ _ (slide_inj _) (slide_inj _) _ ?_
  intro v
  exact (map_rat_smul (slide x) a v).symm

open Period Real

lemma caned {p : Nat.Primes} {Z : ℝ} (t : Traj p ι) (g b : GL ι ℚ_[p.val])
    (hz : 0 < Z) (h : Fr.SubTo Z t.M (fun _ => Fr.rat g)) :
    ∃ col, Caned Z (⟨t, g, b, col⟩ : Sheet p ι) := by
  have (u : ℝ) : ∃ x : Fr p ι, u ∈ slit p →
      columnsOf x ≤ columnsOf (rat g) ∧ Like (Z * exp (-u)) x (t.M u) := by
    by_cases hu : u ∈ slit p
    · obtain ⟨_, hle, hg⟩ := lift_columns (h u hu) (mul_pos hz (exp_pos _))
      exact ⟨_, fun _ => ⟨hle, hg _⟩⟩
    · exact ⟨1, fun h => (hu h).elim⟩
  choose x hx using this
  exact ⟨fun u => columnsOf (x u), fun u hu => (hx u hu).1,
    fun u hu => (hx u hu).2.1.span.antisymm (hx u hu).2.2.span, fun u _ => ⟨_, rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
