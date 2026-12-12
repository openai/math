module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHODE
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHRows
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Triangularization

If monodromy and basepoint jumps are upper triangular for a solution
matrix, and if the subrepresentation has monodromy determinant ±1,
we can make the solution itself upper triangular by a change of gauge
over ℚ[X]. The ODE inputs here are all subsumed by existence of a PV
algebra.

Idea: Normalize the left columns so some square minor is the identity
matrix at basepoint. These normalized columns Z pull back under the
normalized solution (identity at basepoint) to rational constant
vectors by the jump assumption. Thus Z has entries in the PV algebra.
They aren't single-valued, but we can use the adjugate trick. With D
our chosen square minor of Z, we have

  det(D)² • Z = (Z * adj(D) * det(D)) * D.

The scalar on the left and the parenthesized matrix on the right are
single-valued, hence rational functions.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Matrix
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

variable {B : L.Base} {m n : Type*} {S : Subalgebra ℚ (Route B → ℂ)}

theorem MatIn.fixed {M : Matrix m n ℂ} (h : ∀ σ : ℂ ≃+* ℂ, M.map (σ : ℂ →+* ℂ) = M) :
    MatIn S (fun _ => M) := by
  intro i j
  obtain ⟨a,ha⟩ := (Fields.fixed_iff ℚ (M i j)).mp (fun σ =>
    congrArg (fun Y => Y i j) (h σ.toRingEquiv))
  change (fun _ => M i j) ∈ S
  rw [← ha]
  exact S.algebraMap_mem a

theorem map_ev_base (M : Matrix m n ℚ[X]) (σ : ℂ ≃+* ℂ) :
    (M.map (Route.base (B := B)).ev).map (σ : ℂ →+* ℂ) = M.map (Route.base (B := B)).ev :=
  Matrix.ext fun i j => by
    simp only [Matrix.map_apply, ev_base]
    exact DFunLike.congr_fun (Subsingleton.elim ((σ : ℂ →+* ℂ).comp (algebraMap ℚ ℂ))
      (algebraMap ℚ ℂ)) _

variable [Fintype n] [DecidableEq n]

section

variable (A : Route B → GL n ℂ)

/-- Monodromy (using two branches; intended for r.z = s.z). -/
def monoAt (r s : Route B) : GL n ℂ := (A r)⁻¹ * A s

/-- Jump at basepoint. -/
def jump (σ : ℂ ≃+* ℂ) : GL n ℂ :=
  (A .base)⁻¹ * GeneralLinearGroup.map (σ : ℂ →+* ℂ) (A .base)

variable (G H : GL n ℚ[X])

/-- Gauge change by polynomial matrix. -/
def regauge (G : GL n ℚ[X]) (A : Route B → GL n ℂ) (r : Route B) : GL n ℂ :=
  GeneralLinearGroup.map r.ev G * A r

theorem regauge_mul : regauge (G * H) A = regauge G (regauge H A) :=
  funext fun r => by rw [regauge, map_mul, mul_assoc]; rfl

theorem monoAt_regauge {r s : Route B} (e : r.z = s.z) :
    monoAt (regauge G A) r s = monoAt A r s := by
  unfold monoAt regauge
  rw [show s.ev = r.ev by rw [Route.ev, Route.ev, e],
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem jump_regauge (σ : ℂ ≃+* ℂ) :
    jump (regauge G A) σ = jump A σ := by
  let C := GeneralLinearGroup.map (Route.base (B := B)).ev G
  have e : GeneralLinearGroup.map (σ : ℂ →+* ℂ) C = C :=
    Units.ext (map_ev_base _ _)
  unfold jump regauge
  rw [map_mul, e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

variable {A}

theorem FundamentalIn.regauge (pv : PV S) (h : FundamentalIn S A) :
    FundamentalIn S (RH.regauge G A) := by
  have e (r : Route B) : fundamental (RH.regauge G A) r =
      GeneralLinearGroup.map r.ev G * fundamental A r *
        GeneralLinearGroup.map (Route.base (B := B)).ev G⁻¹ := by
    unfold fundamental RH.regauge
    rw [_root_.mul_inv_rev, map_inv]
    simp only [mul_assoc]
  constructor
  · simp_rw [e]
    exact ((pv.mat G.val).mul h.val).mul (.fixed (map_ev_base G⁻¹.val))
  simp_rw [e, _root_.mul_inv_rev]
  simp only [← map_inv, inv_inv]
  exact (MatIn.fixed (map_ev_base G.val)).mul (h.inv.mul (pv.mat G⁻¹.val))

end

namespace Tri

variable [Fintype m] [DecidableEq m]

/-- The Plücker-adjugate trick, assuming columns already normalized.
The index `i` chooses the row minor. -/
theorem columns (pv : PV S) (Z : Route B → Matrix (m ⊕ n) m ℂ)
    (hz : MatIn S Z) (i : m → m ⊕ n)
    (hi : (Z .base).submatrix i id = 1)
    (h : ∀ r s : Route B, r.z = s.z →
      ∃ H : Matrix m m ℂ, Z s = Z r * H ∧ H.det ^ 2 = 1) :
    ∃ G : GL (m ⊕ n) ℚ[X], ∀ r : Route B,
      (G.val.map r.ev * Z r).submatrix Sum.inr id = 0 := by
  let D (r) := (Z r).submatrix i id
  let W (r) := (D r).det • (Z r * (D r).adjugate)
  have single (r s : Route B) (e : r.z = s.z) :
      W r = W s ∧ (D r).det ^ 2 = (D s).det ^ 2 := by
    obtain ⟨H, hZ, hH⟩ := h r s e
    have hD : D s = D r * H := by dsimp only [D]; rw [hZ]; rfl
    refine ⟨?_, by rw [hD, det_mul, mul_pow, hH, mul_one]⟩
    dsimp only [W]
    rw [hZ, hD, det_mul, adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc H,
      mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← mul_smul,
      mul_assoc, ← sq, hH, mul_one]
  have hD : MatIn S D := fun k l => hz (i k) l
  have hW : MatIn S W := .smul hD.det (hz.mul hD.adjugate)
  obtain ⟨N, ⟨P,hP⟩, q,hq⟩ :=
    ((hW.cleared pv (fun r s e => (single r s e).1)).and
     (pv.cleared (f := fun r => (D r).det ^ 2)
       (S.pow_mem hD.det 2) (fun r s e => (single r s e).2))).exists
  have hne : q ≠ 0 := by
    intro he
    have := hq .base
    rw [he, map_zero, show D .base = 1 from hi, det_one, one_pow, mul_one] at this
    exact pow_ne_zero N (Route.base (B := B)).d_ne this.symm
  have eP (r : Route B) : P.map r.ev * D r = r.ev q • Z r := by
    rw [hP, hq]
    dsimp only [W]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one, mul_smul, sq, mul_smul]
  obtain ⟨G,hG⟩ := exists_rows P
  let U (r : Route B) := (G.val.map r.ev).submatrix Sum.inr id * Z r
  have hU : MatIn S U := by
    have : MatIn S (fun r => (G.val.map r.ev).submatrix Sum.inr id) :=
      fun k l => pv.mat G.val (.inr k) l
    exact this.mul hz
  have van (r : Route B) (hr : r.ev q ≠ 0) : U r = 0 := by
    have e : (G.val.map r.ev).submatrix Sum.inr id * P.map r.ev = 0 := by
      change (G.val.map r.ev * P.map r.ev).submatrix Sum.inr id = _
      rw [← Matrix.map_mul]
      change ((G.val * P).submatrix Sum.inr id).map r.ev = 0
      rw [hG, Matrix.map_zero _ (map_zero _)]
    apply (smul_eq_zero.mp (show r.ev q • U r = 0 from ?_)).resolve_left hr
    dsimp only [U]
    rw [← Matrix.mul_smul, ← eP, ← Matrix.mul_assoc, e, Matrix.zero_mul]
  refine ⟨G, fun r => ?_⟩
  change U r = 0
  rw [← r.near_self]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hU.continuousAt pv r).tendsto.mono_left (nhdsWithin_le_nhds (s := {r.z}ᶜ)))
    tendsto_const_nhds ?_
  filter_upwards [r.eventually_z_near.filter_mono nhdsWithin_le_nhds,
    (cofinite_evQ_ne hne).filter_mono (nhdsNE_le_cofinite _)] with w hw hne'
  exact van _ (by rwa [Route.ev, hw])

/-- First m columns. -/
abbrev left (A : GL (m ⊕ n) ℂ) : Matrix (m ⊕ n) m ℂ :=
  A.val.submatrix id Sum.inl

theorem left_mul (A H : GL (m ⊕ n) ℂ) (h : H.val.toBlocks₂₁ = 0) :
    left (A * H) = left A * H.val.toBlocks₁₁ := by
  ext i j
  change (A.val * H.val) i (.inl j) = _
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  suffices ∑ k, A.val i (.inr k) * H.val (.inr k) (.inl j) = 0 by
    rw [this, add_zero]
    rfl
  refine Finset.sum_eq_zero fun k _ => ?_
  change _ * H.val.toBlocks₂₁ k j = 0
  rw [h, Matrix.zero_apply, mul_zero]

theorem minor (A : GL (m ⊕ n) ℂ) :
    ∃ i : m → m ⊕ n, IsUnit ((left A).submatrix i id) := by
  let L := A⁻¹.val.submatrix Sum.inl id
  have e : L * left A = 1 := by
    change (A⁻¹.val * A.val).submatrix Sum.inl Sum.inl = 1
    rw [Units.inv_mul]
    ext; simp [Matrix.one_apply]
  have h := det_mul_rect L (left A)
  rw [e, det_one] at h
  by_contra! hh
  refine one_ne_zero (h.trans (Finset.sum_eq_zero fun i _ => ?_))
  exact mul_eq_zero_of_right _ (not_not.mp fun hn =>
    hh i ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hn)))

end Tri

open Tri

/-- Triangularization lemma. -/
theorem triangularize [Fintype m] [DecidableEq m] {A : Route B → GL (m ⊕ n) ℂ}
    (pv : PV S) (h : FundamentalIn S A)
    (hj : ∀ σ, (jump A σ).val.toBlocks₂₁ = 0)
    (hm : ∀ r s : Route B, r.z = s.z →
      (monoAt A r s).val.toBlocks₂₁ = 0 ∧ (monoAt A r s).val.toBlocks₁₁.det ^ 2 = 1) :
    ∃ G : GL (m ⊕ n) ℚ[X], ∀ r, (regauge G A r).val.toBlocks₂₁ = 0 := by
  obtain ⟨i,U,eU⟩ := minor (A .base)
  let Z (r) := left (A r) * U⁻¹.val
  have norm : (Z .base).submatrix i id = 1 := by
    change ((left _).submatrix i id) * U⁻¹.val = 1
    rw [← eU, Units.mul_inv]
  have recov (r) : Z r * U.val = left (A r) := by
    dsimp only [Z]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have fixed : MatIn S (fun _ => Z .base) := by
    apply MatIn.fixed
    intro σ
    let f := (σ : ℂ →+* ℂ)
    let D := (jump A σ).val.toBlocks₁₁
    have e : (left (A .base)).map f = left (A .base) * D := by
      change left (GeneralLinearGroup.map f (A .base)) = left _ * (jump A σ).val.toBlocks₁₁
      rw [← left_mul _ _ (hj σ), jump, mul_inv_cancel_left]
    let X := U.val * D * (U⁻¹.val.map f)
    have hx : (Z .base).map f = Z .base * X := by
      change (left (A .base) * U⁻¹.val).map f = Z .base * (U.val * D * _)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, recov, Matrix.map_mul, e]
    have hx' : ((Z .base).submatrix i id).map f = (Z .base).submatrix i id * X :=
      congrArg (fun Y => Y.submatrix i id) hx
    rw [norm, Matrix.map_one _ (map_zero f) (map_one f), Matrix.one_mul] at hx'
    exact hx.trans (by rw [← hx', Matrix.mul_one])
  have hz : MatIn S Z :=
    (h.val.mul fixed).congr fun r => by
      dsimp only [Z]
      rw [← Matrix.mul_assoc]
      change left (fundamental A r * A .base) * _ = _
      rw [fundamental, inv_mul_cancel_right]
  have mon (r s : Route B) (hrs : r.z = s.z) :
      ∃ H : Matrix m m ℂ, Z s = Z r * H ∧ H.det ^ 2 = 1 := by
    obtain ⟨h₁,h₂⟩ := hm r s hrs
    let D := (monoAt A r s).val.toBlocks₁₁
    refine ⟨U.val * D * U⁻¹.val, ?_, ?_⟩
    · dsimp only [D]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, recov,
        ← left_mul _ _ h₁, monoAt, mul_inv_cancel_left]
    rw [det_mul, det_mul, mul_comm _ D.det, mul_assoc, ← det_mul, Units.mul_inv,
      det_one, mul_one]
    exact h₂
  obtain ⟨G,hG⟩ := columns pv Z hz i norm mon
  refine ⟨G, fun r => ?_⟩
  change (G.val.map r.ev).submatrix Sum.inr id * left (A r) = 0
  rw [← recov, ← Matrix.mul_assoc]
  change (G.val.map r.ev * Z r).submatrix Sum.inr id * _ = 0
  rw [hG, Matrix.zero_mul]

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
