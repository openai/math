module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Frost
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import Mathlib.RingTheory.Henselian

/-!
# A stabilizer test
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Fr Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p

lemma raise_integral {d : ℝ} (hd : 0 < d) {x : Fr p ι} (hx : Mate d x 1) :
    ∃ y : GL ι A, Twin d x (GeneralLinearGroup.map (algebraMap A R) y) := by
  let m := algebraMap A R
  let I := (ideal p d).comap m
  let s := Ideal.Quotient.mk I
  let r := Ideal.Quotient.mk (ideal p d)
  have loc : IsLocalHom s := by
    change IsLocalHom (Ideal.Quotient.mk ((Tags.depth p _ d).comap (algebraMap A R)))
    rw [Tags.comap_depth]
    exact isLocalHom_of_le_jacobson_bot _ (Witt.bracket_le_jacobson
      (div_pos hd (Digit.logP_pos p)))
  have lift (z : Matrix ι ι R) (hz : IntM d z) :
      ∃ y, r.mapMatrix z = r.mapMatrix (m.mapMatrix y) := by
    choose y hy using hz
    exact ⟨of y, Matrix.ext (fun i j => Ideal.Quotient.eq.mpr (hy i j))⟩
  rw [mate_one_iff] at hx
  obtain ⟨a,ha⟩ := lift _ hx.1
  obtain ⟨b,hb⟩ := lift _ hx.2
  have e : r.mapMatrix (m.mapMatrix (a*b)) = r.mapMatrix (m.mapMatrix 1) := by
    rw [map_mul,map_mul,← ha,← hb,← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one,map_one,map_one]
  have he : s.mapMatrix a * s.mapMatrix b = 1 := by
    rw [← map_mul,← map_one s.mapMatrix]
    ext i j
    apply Ideal.Quotient.eq.mpr
    change m _ ∈ ideal p d
    rw [map_sub]
    exact Ideal.Quotient.eq.mp (congrArg (fun u => u i j) e)
  have hu : IsUnit a := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit s
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one _ he
  exact ⟨hu.unit, Units.ext ha⟩

lemma Coset.close_iff_mate {n : ℕ} {E : Type} {d : ℝ} (hd : 0 < d) {x y : Gauge n E R} :
    Close (ideal p d) (mk A x) (mk A y) ↔ ∀ e, Mate d (x e) (y e) := by
  refine ⟨fun h => h.mate, fun h => ?_⟩
  choose z hz using fun e => raise_integral hd (x := (x e)⁻¹*y e)
    (by simpa using (h e).symm.left (x e)⁻¹)
  refine close_mk.mpr ⟨z, (Gauge.congr_iff_twin ..).mpr (fun e => ?_)⟩
  exact (mul_inv_cancel_left (x e) (y e)) ▸ (Twin.refl _).mul (hz e).symm


lemma latch {d : ℝ} {x g : Fr p ι} {a : Rˣ} (hx : Duo d a x 1)
    (hg : IntM d (((a*a)⁻¹).val • (g.val - 1))) :
    SubAt d (g*x) x := by
  rw [Duo,scale_subAt,scale_subAt,inv_one,one_mul,mul_one] at hx
  have H := (hx.2.mul hg).mul hx.1
  rw [mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_mul_assoc,smul_smul, ← mul_assoc a.val, ← Units.val_mul, ← Units.val_mul,
    mul_inv_cancel,Units.val_one,
    one_smul,mul_sub,mul_one,sub_mul,← Units.val_mul,← Units.val_mul,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,mul_assoc] at H
  intro i j
  simpa using (H i j).add (intM_one i j)

lemma mate_latch {d : ℝ} {x g : Fr p ι} {a : Rˣ} (hx : Duo d a x 1)
    (hg : IntM d (((a*a)⁻¹).val • (g.val - 1)))
    (hg' : IntM d (((a*a)⁻¹).val • ((g⁻¹).val - 1))) :
    Mate d x (g*x) := by
  exact ⟨by simpa using (latch hx hg').left g, latch hx hg⟩

end OAI.NumberTheory.Langlands.LatticeModifications
