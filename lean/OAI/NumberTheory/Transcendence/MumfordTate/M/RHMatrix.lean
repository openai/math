module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHPV
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Matrices of multivalued functions
-/

@[expose] public section
noncomputable section

open Polynomial Filter Matrix
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

variable {B : L.Base} {m n p : Type*}

section calculus

lemma matrix_hasDerivAt [Fintype n] {f : ℂ → Matrix m n ℂ} {f' : Matrix m n ℂ} {a : ℂ} :
    HasDerivAt f f' a ↔ ∀ i j, HasDerivAt (fun z => f z i j) (f' i j) a :=
  hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)

namespace HasD

variable {A A' : Route B → Matrix m n ℂ} [Fintype n]

theorem matrix :
    HasD A A' ↔ ∀ i j, HasD (fun r => A r i j) (fun r => A' r i j) :=
  ⟨fun h i j r => matrix_hasDerivAt.mp (h r) i j, fun h r =>
    matrix_hasDerivAt.mpr fun i j => h i j r⟩

theorem transpose [Fintype m] (h : HasD A A') :
    HasD (fun r => (A r)ᵀ) (fun r => (A' r)ᵀ) :=
  matrix.mpr fun i j => matrix.mp h j i

theorem eval_matrix (M : Matrix m n ℚ[X]) :
    HasD (B := B) (fun r => M.map r.ev)
      (fun r => (M.map Polynomial.derivative).map r.ev) :=
  matrix.mpr fun i j => ev (M i j)

end HasD

open scoped Matrix.Norms.Operator

variable [Fintype n] [DecidableEq n]

theorem deriv_GL_inv (A : ℂ → GL n ℂ) {D : Matrix n n ℂ} {a : ℂ}
    (h : HasDerivAt (fun z => (A z).val) D a) :
    HasDerivAt (fun z => (A z)⁻¹.val) (-((A a)⁻¹.val * D * (A a)⁻¹.val)) a := by
  have h' := (hasFDerivAt_ringInverse (A a)).comp_hasDerivAt a h
  simp only [Function.comp_def, Ring.inverse_unit] at h'
  exact h'

theorem deriv_GL_inv_of_ode (A : ℂ → GL n ℂ) {M : Matrix n n ℂ} {a : ℂ}
    (h : HasDerivAt (fun z => (A z).val) (-(M * (A a).val)) a) :
    HasDerivAt (fun z => (A z)⁻¹.val) ((A a)⁻¹.val * M) a := by
  have k := deriv_GL_inv A h
  rwa [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one, Matrix.mul_neg, neg_neg] at k

variable {Y Y' Z Z' : Route B → Matrix n n ℂ}

theorem HasD.mul (h : HasD Y Y') (k : HasD Z Z') :
    HasD (fun r => Y r * Z r) (fun r => Y' r * Z r + Y r * Z' r) := by
  intro r
  have d := (h r).mul (k r)
  rwa [r.near_self] at d

theorem HasD.mul_const (h : HasD Y Y') (C : Matrix n n ℂ) :
    HasD (fun r => Y r * C) (fun r => Y' r * C) :=
  fun r => (h r).mul_const C

theorem HasD.const_mul (h : HasD Y Y') (C : Matrix n n ℂ) :
    HasD (fun r => C * Y r) (fun r => C * Y' r) :=
  fun r => (h r).const_mul C

end calculus

namespace HasD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y Y' Z' : Route B → E}

lemma unique (h : HasD Y Y') (k : HasD Y Z') (r) : Y' r = Z' r :=
  (h r).unique (k r)

lemma congr_deriv (h : HasD Y Y') (e : ∀ r, Y' r = Z' r) : HasD Y Z' := by
  rwa [← funext e]

lemma smul {g g' : Route B → ℂ} (h : HasD g g') (k : HasD Y Y') :
    HasD (fun r => g r • Y r) (fun r => g r • Y' r + g' r • Y r) := by
  intro r
  have d := (h r).smul (k r)
  rwa [r.near_self] at d

end HasD

/-- Entries in prescribed algebra. -/
def MatIn (S : Subalgebra ℚ (Route B → ℂ)) (A : Route B → Matrix m n ℂ) : Prop :=
  ∀ i j, (fun r => A r i j) ∈ S

variable {S : Subalgebra ℚ (Route B → ℂ)}

namespace MatIn

variable {A A' : Route B → Matrix m n ℂ}

def lift (h : MatIn S A) : Matrix m n S := of fun i j => ⟨_, h i j⟩

abbrev ev (S : Subalgebra ℚ (Route B → ℂ)) (r : Route B) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) r).comp S.val.toRingHom

lemma of_eval (M : Matrix m n S) (e : ∀ r, M.map (ev S r) = A r) :
    MatIn S A := by
  intro i j
  simp_rw [← e]
  exact (M i j).prop

lemma congr (h : MatIn S A) (e : ∀ r, A r = A' r) : MatIn S A' := by
  rwa [← funext e]

lemma neg (h : MatIn S A) : MatIn S (fun r => - A r) :=
  fun i j => S.neg_mem (h i j)

lemma smul {g : Route B → ℂ} (hg : g ∈ S) (h : MatIn S A) :
    MatIn S (fun r => g r • A r) :=
  fun i j => S.mul_mem hg (h i j)

lemma mul [Fintype n] {D : Route B → Matrix n p ℂ}
    (h : MatIn S A) (k : MatIn S D) :
    MatIn S (fun r => A r * D r) :=
  of_eval (h.lift * k.lift) fun _ => Matrix.map_mul ..

lemma transpose (h : MatIn S A) : MatIn S (fun r => (A r)ᵀ) :=
  fun i j => h j i

lemma det [Fintype n] [DecidableEq n] {Y : Route B → Matrix n n ℂ}
    (h : MatIn S Y) : (fun r => (Y r).det) ∈ S := by
  have e : h.lift.det.val = fun r => (Y r).det :=
    funext fun r => (ev S r).map_det _
  rw [← e]; exact h.lift.det.prop

lemma adjugate [Fintype n] [DecidableEq n] {Y : Route B → Matrix n n ℂ}
    (h : MatIn S Y) : MatIn S (fun r => (Y r).adjugate) :=
  of_eval h.lift.adjugate fun r => (ev S r).map_adjugate _

lemma const (M : Matrix m n ℚ) : MatIn S (fun _ => M.map (algebraMap ℚ ℂ)) :=
  fun i j => S.algebraMap_mem (M i j)

lemma cleared [Finite m] [Finite n] (pv : PV S) (h : MatIn S A) (hs : Single A) :
    ∀ᶠ N : ℕ in atTop, ∃ M : Matrix m n ℚ[X], ∀ r, M.map r.ev = r.d ^ N • A r := by
  have aux : ∀ᶠ N : ℕ in atTop, ∀ i j, ∃ p : ℚ[X],
      ∀ r : Route B, r.ev p = r.d ^ N * A r i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      pv.cleared (h i j) (fun r s e => congrArg (fun Y => Y i j) (hs r s e))
  filter_upwards [aux] with N hN
  choose p hp using hN
  exact ⟨of p, fun r => Matrix.ext fun i j => hp i j r⟩

lemma continuousAt (pv : PV S) (h : MatIn S A) (r : Route B) :
    ContinuousAt (fun w => A (r.near w)) r.z :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
    obtain ⟨_, _, k⟩ := pv.diff _ (h i j)
    exact (k r).continuousAt

end MatIn

lemma PV.mat (h : PV S) (M : Matrix m n ℚ[X]) :
    MatIn S (fun r => M.map r.ev) :=
  fun i j => h.poly (M i j)

lemma matrix_eq_of_routes (B : L.Base) {M N : Matrix m n ℚ[X]}
    (h : ∀ r : Route B, M.map r.ev = N.map r.ev) : M = N :=
  Matrix.ext fun i j => eq_of_routes B fun r => congrArg (fun Y => Y i j) (h r)

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
