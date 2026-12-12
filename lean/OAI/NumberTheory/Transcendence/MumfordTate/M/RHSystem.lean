module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHUpper
public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHResidue
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraization for log systems
-/

@[expose] public section
noncomputable section

open Polynomial Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {B : L.Base} {n : Type*}

lemma line_unit {p : ℚ[X]} (h : ∀ r : Route B, r.ev p ≠ 0) :
    IsUnit (algebraMap ℚ[X] B.line.R p) := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h .base (map_zero _)).elim
  | unit p hp => exact hp.map _
  | mul p q _ hq ih =>
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at h
    rw [map_mul]
    refine IsUnit.mul (isUnit_of_dvd_unit (_root_.map_dvd _ ?_) B.line.d_unit)
      (ih (fun r => (h r).2))
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hq.degree_pos.ne'
    by_contra hd
    have c := (hq.coprime_iff_not_dvd.mpr hd).map (evQ z)
    have pne : evQ z B.line.d ≠ 0 := by
      intro he
      rw [he, show evQ z q = 0 from hz] at c
      simp at c
    exact (h ⟨⟨z, (plane_iff _).mpr pne⟩, direct _ _⟩).1 hz

variable [Fintype n] [DecidableEq n]

lemma line_matrix_unit {P : Matrix n n ℚ[X]}
    (h : ∀ r : Route B, IsUnit (P.map r.ev)) :
    IsUnit (P.map (algebraMap ℚ[X] B.line.R)) := by
  rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact line_unit fun r => by
    rw [RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).mp (h r)).ne_zero

/-- Solution recovered modules for a canonical log system. -/
structure Model (S : Subalgebra ℚ (Route B → ℂ))
    (M : Matrix n n ℚ[X]) (A : Route B → GL n ℂ) : Prop extends FundamentalIn S A where
  pv : PV S
  canonical : Canonical B M
  sol : Solution M A

/-- Gauge-transformed coefficient matrix. -/
def transform (B : L.Base) (G : GL n ℚ[X]) (M : Matrix n n ℚ[X]) : Matrix n n ℚ[X] :=
  (G.val * M - B.line.d • G.val.map Polynomial.derivative) * G⁻¹.val

lemma transform_eval (B : L.Base) (G : GL n ℚ[X]) (M : Matrix n n ℚ[X]) (z : ℂ) :
    (transform B G M).map (evQ z) =
      (G.val.map (evQ z) * M.map (evQ z) - evQ z B.line.d •
        (G.val.map Polynomial.derivative).map (evQ z)) * G⁻¹.val.map (evQ z) := by
  rw [transform, Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
    Matrix.map_smul' _ _ _ (map_mul _)]

variable {S : Subalgebra ℚ (Route B → ℂ)} {M : Matrix n n ℚ[X]} {A : Route B → GL n ℂ}

lemma Canonical.transform (h : Canonical B M) (G : GL n ℚ[X]) :
    Canonical B (transform B G M) := by
  intro z hz u e
  rw [transform_eval, (pole_iff _).mp hz, zero_smul, sub_zero] at e
  apply h z hz u
  let g := GeneralLinearGroup.map (evQ z) G
  let m := M.map (evQ z)
  let c := evQ z (derivative B.line.d) * u
  have : g⁻¹.val * (g.val * m * g⁻¹.val - c • 1) * g.val = m - c • 1 := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.inv_mul,
      mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul, one_mul]
  change (g.val * m * g⁻¹.val - c • 1).det = 0 at e
  change (m - c • 1).det = 0
  rw [← this, det_mul, det_mul, e, mul_zero, zero_mul]

open scoped Matrix.Norms.Operator in
lemma Solution.transform (h : Solution M A) (G : GL n ℚ[X]) :
    Solution (transform B G M) (regauge G A) := by
  refine ((HasD.eval_matrix G.val).mul h.hasD).congr_deriv fun r => ?_
  let g := GeneralLinearGroup.map r.ev G
  let dG := (G.val.map Polynomial.derivative).map r.ev
  have e : r.conn (RH.transform B G M) * g.val = g.val * r.conn M - dG := by
    rw [Route.conn, RH.conn, transform_eval, Matrix.smul_mul, mul_assoc]
    change r.d⁻¹ • ((_ - r.d • dG) * (g⁻¹.val * g.val)) = _
    rw [Units.inv_mul, mul_one, smul_sub, inv_smul_smul₀ r.d_ne, ← Matrix.mul_smul]
    rfl
  change dG * _ + g.val * _ = -(_ * (g.val * _))
  rw [← mul_assoc (r.conn _), e, sub_mul, neg_sub, mul_assoc, mul_neg, sub_eq_add_neg]

lemma Model.transform (h : Model S M A) (G : GL n ℚ[X]) :
    Model S (transform B G M) (regauge G A) :=
  ⟨h.toFundamentalIn.regauge G h.pv, h.pv, h.canonical.transform G, h.sol.transform G⟩

omit [Fintype n] [DecidableEq n] in
lemma Route.conn_zero (r : Route B) :
    r.conn (0 : Matrix n n ℚ[X]) = 0 := by
  rw [Route.conn, RH.conn, Matrix.map_zero _ (map_zero _), smul_zero]

/-- Trivialization when monodromy is trivial. -/
theorem Model.trivialize (h : Model S M A) (hs : Single A) :
    ∃ G : GL n ℚ[X], ∀ r, regauge G A r = A .base := by
  have hf : Single (fundamental A) := fun r s e => by
    rw [fundamental, fundamental, hs r s e]
  obtain ⟨P,hP⟩ := no_pole h.pv h.val
    (fun r s e => congrArg Units.val (hf r s e))
    (by
      unfold Morphism
      simp_rw [Route.conn_zero, Matrix.mul_zero, zero_sub]
      exact h.sol.fundamental) h.canonical.lt_one Canonical.zero.nonneg
  obtain ⟨Q,hQ⟩ := no_pole h.pv h.inv
    (fun r s e => by rw [hf r s e])
    (by
      unfold Morphism
      simp_rw [Route.conn_zero, Matrix.zero_mul, sub_zero]
      exact h.sol.fundamental.inv) Canonical.zero.lt_one h.canonical.nonneg
  have e : Q * P = 1 := matrix_eq_of_routes B fun r => by
    rw [Matrix.map_mul, hQ, hP, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  let G := Units.mkOfMulEqOne Q P e
  refine ⟨G, fun r => ?_⟩
  rw [regauge, show GeneralLinearGroup.map r.ev G = (fundamental A r)⁻¹ from
      Units.ext (hQ r), fundamental, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]

section pairing

/-- Pull a pairing back by a matrix. -/
def pull (a : GL n ℂ) (C : Matrix n n ℂ) : Matrix n n ℂ := a.valᵀ * C * a.val

theorem pull_mul (a b : GL n ℂ) (C : Matrix n n ℂ) :
    pull (a * b) C = pull b (pull a C) := by
  simp only [pull, Units.val_mul, transpose_mul, Matrix.mul_assoc]

theorem pull_one (C : Matrix n n ℂ) : pull 1 C = C := by
  simp [pull]

theorem map_pull (f : ℂ →+* ℂ) (a : GL n ℂ) (C : Matrix n n ℂ) :
    (pull a C).map f = pull (GeneralLinearGroup.map f a) (C.map f) := by
  rw [pull, Matrix.map_mul, Matrix.map_mul]; rfl

theorem pull_unit (a : GL n ℂ) {C : Matrix n n ℂ} (h : IsUnit C) :
    IsUnit (pull a C) := by
  have u : IsUnit a.valᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact isUnits_det_units a
  exact (u.mul h).mul a.isUnit

open scoped Matrix.Norms.Operator in
lemma Solution.pair_morphism (h : Solution M A) (C : Matrix n n ℂ) :
    Morphism (-Mᵀ) M (fun r => pull (A r)⁻¹ C) := by
  refine ((h.inv.transpose.mul_const C).mul h.inv).congr_deriv fun r => ?_
  have e : r.conn (-Mᵀ) = -(r.conn M)ᵀ := by
    unfold Route.conn RH.conn
    rw [Matrix.map_neg _ (map_neg _), transpose_map, smul_neg, transpose_smul]
  rw [transpose_mul, e, neg_mul, sub_neg_eq_add, add_comm]
  simp only [pull, Matrix.mul_assoc]

/-- An invariant pairing (including jump condition) has a polynomial form. -/
theorem Model.pair (h : Model S M A) {C : Matrix n n ℂ} (hc : IsUnit C)
    (hm : ∀ r s : Route B, r.z = s.z → pull (monoAt A r s) C = C)
    (hj : ∀ σ, pull (jump A σ) C = C.map (σ : ℂ →+* ℂ)) :
    ∃ P : Matrix n n ℚ[X], (∀ r, pull (A r) (P.map r.ev) = C) ∧
      IsUnit (P.map (algebraMap ℚ[X] B.line.R)) := by
  have hb : MatIn S (fun _ => pull (A .base)⁻¹ C) := by
    apply MatIn.fixed
    intro σ
    rw [map_pull, map_inv, ← hj, ← pull_mul, jump, mul_inv_cancel_right]
  have hy : MatIn S (fun r => pull (A r)⁻¹ C) :=
    ((h.inv.transpose.mul hb).mul h.inv).congr fun r => by
      change pull (fundamental A r)⁻¹ _ = _
      rw [← pull_mul, fundamental, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_left]
  have hs : Single (fun r => pull (A r)⁻¹ C) := by
    intro r s e
    dsimp only
    rw [show (A r)⁻¹ = monoAt A r s * (A s)⁻¹ by rw [monoAt, mul_inv_cancel_right],
      pull_mul, hm r s e]
  obtain ⟨P,hP⟩ := no_pole h.pv hy hs (h.sol.pair_morphism C)
    h.canonical.dual_lt h.canonical.nonneg
  refine ⟨P, fun r => ?_, line_matrix_unit (fun r => ?_)⟩
  · rw [hP, ← pull_mul, inv_mul_cancel, pull_one]
  rw [hP]
  exact pull_unit _ hc

end pairing

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
