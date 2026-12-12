module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactRegular

/-!
# Constant strands

Matrix inclusions into journeys. If the de Rham map is constant,
the logarithmic connection numerators agree strictly. Travel and
ODE structures descend along such period maps.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

variable {B : L.Base} {l m n : Type}

section Matrices
variable {R S : Type*} [CommRing R] [CommRing S]

lemma qcast [Algebra ℚ S] (d : Matrix n m ℚ) (f : ℚ →+* R) (g : R →+* S) :
    (d.map f).map g = d.map (algebraMap ℚ S) :=
  congrArg (fun k : ℚ →+* S => d.map k) (Subsingleton.elim (g.comp f) _)

lemma icast (d : Matrix n m ℤ) (f : ℤ →+* R) (g : R →+* S) :
    (d.map f).map g = d.map (algebraMap ℤ S) :=
  congrArg (fun k : ℤ →+* S => d.map k) (Subsingleton.elim (g.comp f) _)

lemma cast_one [DecidableEq n] (f : R →+* S) : (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma cast_zero (f : R →+* S) : (0 : Matrix n m R).map f = 0 :=
  Matrix.map_zero _ (map_zero _)

variable [Fintype n] [DecidableEq m]

lemma cast_left {d : Matrix n m R} {e : Matrix m n R}
    (h : e * d = 1) (f : R →+* S) :
    e.map f * d.map f = 1 := by rw [← Matrix.map_mul, h, cast_one]

variable [Fintype m] [DecidableEq n]

lemma commute_power {d : Matrix n m R} {X : Matrix m m R} {Y : Matrix n n R}
    (h : Y * d = d * X) (k : ℕ) : Y^k * d = d * X^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]

end Matrices

lemma qcast_zero (d : Matrix n m ℚ) :
    (d.map cp).map (evalRingHom 0) = d := Matrix.ext fun _ _ => eval_C

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {J : Journey B m} {K : Journey B n}
  {b : Matrix n m ℤ} {d : Matrix n m ℚ}

/-- Constant maps. -/
def Sync (J : Journey B m) (K : Journey B n) (b : Matrix n m ℤ) (d : Matrix n m ℚ) : Prop :=
  ∀ r, (K.P r).val * b.map ic = d.map qc * (J.P r).val

lemma sync_iff :
    Sync J K b d ↔ Strand.Connects ⟨b,d.map (algebraMap ℚ B.line.R)⟩ J K := by
  simp only [Sync, Strand.Connects, qcast]

namespace Sync

lemma mon (h : Sync J K b d) (j : J.Travels) (k : K.Travels) (p) :
    K.mon p * b = b * J.mon p :=
  (sync_iff.mp h).mon j k p

lemma inv (h : Sync J K b d) (r) :
    (K.P r)⁻¹.val * d.map qc = b.map ic * (J.P r)⁻¹.val := by
  rw [gl_inv_mul_eq, ← Matrix.mul_assoc, h, gl_mul_inv_cancel_right]

lemma travel_equation (h : Sync J K b d) (k : K.Travels) (p : B.Loop) (r) :
    b.map ic * ((J.P r)⁻¹.val * (J.P (pre p r)).val) =
      (K.mon p).map ic * b.map ic := by
  rw [← Matrix.mul_assoc, ← h.inv, Matrix.mul_assoc, ← h, k, Matrix.mul_assoc,
    gl_inv_mul_cancel_left]

lemma travels (h : Sync J K b d) (k : K.Travels)
    {c : Matrix m n ℤ} (hb : c * b = 1)
    (e : ∀ p, J.mon p = c * K.mon p * b) : J.Travels := by
  intro p r
  rw [e, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc (c.map ic),
    ← h.travel_equation k p r, ← Matrix.mul_assoc (c.map ic),
    cast_left hb, Matrix.one_mul, gl_mul_inv_cancel_left]

variable {N : Matrix m m ℚ[X]} {M : Matrix n n ℚ[X]}

open scoped Matrix.Norms.Elementwise in
lemma numerator (h : Sync J K b d)
    (j : J.Runs (finiteConn B N)) (k : K.Runs (finiteConn B M)) :
    M * d.map cp = d.map cp * N := by
  refine matrix_eq_of_routes B fun r => ?_
  have w := (sync_iff.mp h).horizontal j k
  simp only [Horizontal, qcast] at w
  have t := (HasDerivAt.unique (F := Matrix n m ℂ) (w r) (HasD.constantMx (d.map qc) r))
  dsimp only [finiteConn, Route.conn, conn] at t
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub] at t
  rw [Matrix.map_mul, Matrix.map_mul, qcast]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp t).resolve_left (inv_ne_zero r.d_ne))).symm

lemma residue (h : Sync J K b d)
    (j : J.Runs (finiteConn B N)) (k : K.Runs (finiteConn B M)) :
    cuspRes M * d = d * cuspRes N := by
  have e := congrArg (fun X => X.map (evalRingHom 0)) (h.numerator j k)
  simpa only [Matrix.map_mul, qcast_zero, cuspRes] using e

lemma nil (h : Sync J K b d)
    (j : J.Runs (finiteConn B N)) (k : K.Runs (finiteConn B M))
    {c : Matrix m n ℚ} (hd : c * d = 1) (hn : IsNilpotent (cuspRes M)) :
    IsNilpotent (cuspRes N) := by
  obtain ⟨a,ha⟩ := hn
  refine ⟨a, mat_cancel_left (minj_of_leftInverse hd) ?_⟩
  rw [← commute_power (h.residue j k), ha, Matrix.zero_mul, Matrix.mul_zero]

lemma runs (h : Sync J K b d) (k : K.Runs (finiteConn B M))
    {c : Matrix m n ℚ} (hd : c * d = 1)
    (e : N = c.map cp * M * d.map cp) :
    J.Runs (finiteConn B N) := by
  refine runs_descend _ _ h (HasD.constantMx (c.map qc)) (fun _ => cast_left hd qc)
    k (fun r => ?_)
  dsimp only [finiteConn, Route.conn, conn]
  rw [e, Matrix.map_mul, Matrix.map_mul, qcast, qcast, sub_zero, Matrix.mul_smul,
    Matrix.smul_mul]

end Sync

lemma restrict_GL {P : GL n ℂ} {b d : Matrix n m ℂ}
    (hb : Function.Injective b.mulVec)
    (h : ∃ Y, P.val * b = d * (Y : Matrix m m ℂ)) :
    ∃ X : GL m ℂ, P.val * b = d * X.val := by
  obtain ⟨Y,hY⟩ := h
  have t : IsUnit Y := Matrix.mulVec_injective_iff_isUnit.mp
    (minj_of_mul (A := d) (by rw [← hY]; exact minj_mul (minj_gl _) hb))
  exact ⟨t.unit,hY⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
