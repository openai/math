module

public import OAI.NumberTheory.Langlands.LocalWD.P.Model
public import OAI.NumberTheory.Langlands.LocalWD.PhiRing.Transitions
public import OAI.NumberTheory.Langlands.FRep
import OAI.NumberTheory.Langlands.StOps
import Mathlib.RingTheory.Flat.Basic

/-!
# Crystalline matrices
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.P

open Topology Filter Module
open scoped TensorProduct

set_option autoImplicit false

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {K : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {j : ClosureHom ℚ_[p] K}

variable [PeriodRingFacts]

variable (p)

abbrev ACris := QpBar p ⊗[ℚ_[p]] BCris p

@[expose] def cris : ACris p →ₐ[QpBar p] A p :=
  Algebra.TensorProduct.map (.id ..) (IsScalarTower.toAlgHom ..)

private def emb := IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BSt p)

theorem cris_injective : Function.Injective (cris p) :=
  Flat.lTensor_preserves_injective_linearMap (M := QpBar p) (emb p).toLinearMap
    (fun _ _ h => BCris.injective p (by
      rw [IsScalarTower.algebraMap_apply _ (BSt p),
        IsScalarTower.algebraMap_apply (BCris p) (BSt p) (BdR p)]
      exact congrArg (algebraMap (BSt p) (BdR p)) h))

theorem cris_exact : Function.Exact (cris p) (d p) :=
  Flat.lTensor_exact (M := QpBar p)
    (show Function.Exact (emb p).toLinearMap (BSt.N p) from fun _ => BSt.N_eq_zero)

variable {p}

omit [PeriodRingFacts] in
theorem cris_tmul (a : QpBar p) (x : BCris p) :
    cris p (a ⊗ₜ[ℚ_[p]] x) = a ⊗ₜ[ℚ_[p]] algebraMap _ _ x := rfl

omit [LocalFld K] [IsUltrametricDist K] in
theorem gal_cris (j : ClosureHom ℚ_[p] K) (g : AbsGal K) (x : ACris p) :
    gal p (j.galMap g) (cris p x) =
      cris p ((BCris.rep j.galMap.toMonoidHom g).baseChange (QpBar p) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul => rw [cris_tmul, gal_tmul, BSt.smul_cris]; rfl

theorem phi_cris (i : ℕ) (x : ACris p) :
    (phi p ^ i) (cris p x) =
      cris p (((BCris.phi p) ^ i).toLinearMap.baseChange (QpBar p) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul =>
    rw [cris_tmul, ← zpow_natCast, phi_zpow_tmul, BSt.phi_zpow_cris, zpow_natCast]
    rfl

theorem cris_unit {x : ACris p} (hu : IsUnit (cris p x)) : IsUnit x := by
  obtain ⟨y,h⟩ := isUnit_iff_exists_inv.mp hu
  have hd := (d p).leibniz (cris p x) y
  rw [h, Derivation.map_one_eq_zero, (cris_exact p _).mpr ⟨_,rfl⟩, smul_zero,
    add_zero, smul_eq_mul] at hd
  obtain ⟨z,rfl⟩ := (cris_exact p y).mp (hu.mul_right_eq_zero.mp hd.symm)
  exact isUnit_iff_exists_inv.mpr ⟨z, cris_injective p (by rw [map_mul, h, map_one])⟩

open PhiRing

variable {m : Type}

theorem d_zero (Y : Matrix m m (A p)) :
    Y.map (d p) = 0 ↔ ∃ Z : Matrix m m (ACris p), Z.map (cris p) = Y := by
  constructor
  · intro h
    choose z hz using fun i j => (cris_exact p _).mp (Matrix.ext_iff.mpr h i j)
    exact ⟨Matrix.of z, Matrix.ext hz⟩
  · rintro ⟨Z,rfl⟩
    exact Matrix.ext fun i j => (cris_exact p _).mpr ⟨Z i j, rfl⟩

variable [Fintype m] [DecidableEq m] {X : FRep (QpBar p) (AbsGal K)}
  (hj : Isometry j.base) (b : Basis m (QpBar p) X) (Y : Matrix m m (ACris p))

theorem unit_iff : IsUnit (Y.map (cris p)) ↔ IsUnit Y := by
  refine ⟨?_, fun h => unit_map h _⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    ← show cris p Y.det = (Y.map (cris p)).det from (cris p).map_det _]
  exact cris_unit

theorem act_cris (g : AbsGal K) :
    (model hj).act b g (Y.map (cris p)) = Y.map (cris p) ↔
    mat _ b b (X.ρ g) *
      Y.map ((BCris.rep j.galMap.toMonoidHom g).baseChange (QpBar p)) = Y := by
  rw [← (Matrix.map_injective (cris_injective p)).eq_iff
    (b := Y)]
  rw [Matrix.map_mul, map_mat, PhiRing.act, rep]
  apply Iff.of_eq
  congr 2
  exact Matrix.ext fun _ _ => gal_cris j g _

omit [DecidableEq m] in
theorem phi_cris_matrix (i : ℕ) (M : Matrix m m (QpBar p))
    (h : Y.map (((BCris.phi p) ^ i).toLinearMap.baseChange (QpBar p)) *
      M.map (algebraMap _ _) = Y) :
    (Y.map (cris p)).map ⇑(phi p ^ i) * M.map (algebraMap _ _) = Y.map (cris p) := by
  have e := congrArg (Matrix.map · (cris p)) h
  beta_reduce at e
  rw [Matrix.map_mul] at e
  refine Eq.trans ?_ e
  congr 1
  · exact Matrix.ext fun _ _ => phi_cris i _
  · exact Matrix.ext fun _ _ => ((cris p).commutes _).symm

end OAI.NumberTheory.Langlands.LocalWD.P
