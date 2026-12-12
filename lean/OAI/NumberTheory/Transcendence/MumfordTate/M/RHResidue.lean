module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHODE
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Removing poles

A single-valued matrix in a PV algebra is actually polynomial if it
intertwines log systems whose residues satisfy a nonresonance condition.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

variable {B : L.Base} {n : Type*}

lemma dvd_of_pole {p : ℚ[X]} (h : ∀ z ∈ B.poles, evQ z p = 0) : B.line.d ∣ p := by
  by_cases hp : p = 0
  · rw [hp]; exact dvd_zero _
  apply (Polynomial.map_dvd_map' (algebraMap ℚ ℂ)).mp
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots (Polynomial.map_ne_zero B.line.ne)
    ((Multiset.le_iff_subset (nodup_roots B.sep.map)).mpr fun z hz => ?_)
  refine (mem_roots (Polynomial.map_ne_zero hp)).mpr ?_
  exact (evQ_eq ..).symm.trans (h z ((pole_iff _).mpr
    ((evQ_eq ..).trans ((mem_roots'.mp hz).2))))

lemma smul_of_pole {P : Matrix n n ℚ[X]} (h : ∀ z ∈ B.poles, P.map (evQ z) = 0) :
    ∃ Q, P = B.line.d • Q := by
  have e (i j) : B.line.d ∣ P i j :=
    dvd_of_pole fun z hz => congrArg (fun Y => Y i j) (h z hz)
  choose Q hQ using e
  exact ⟨of Q, Matrix.ext hQ⟩

variable [Fintype n] [DecidableEq n]

/-- Nonzero intertwiner implies shared eigenvalue. -/
lemma shared_eigen {L R Y : Matrix n n ℂ}
    (hne : Y ≠ 0) (e : L * Y = Y * R) :
    ∃ z : ℂ, (L - z • 1).det = 0 ∧ (R - z • 1).det = 0 := by
  let W : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {y | L * y = y * R}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change L * (x + y) = (x + y) * R
        rw [mul_add, add_mul]
        exact congrArg₂ _ hx hy
      smul_mem' := fun c x hx => by
        change L * (c • x) = c • x * R
        rw [Matrix.mul_smul, Matrix.smul_mul]
        exact congrArg (c • ·) hx }
  have : Nontrivial W := ⟨⟨⟨Y,e⟩, 0, fun he => hne (congrArg Subtype.val he)⟩⟩
  let T : Module.End ℂ W := {
    toFun x := ⟨L * x.val, by
      change L * (L * x.val) = L * x.val * R
      rw [mul_assoc]; exact congrArg (L * ·) x.prop⟩
    map_add' _ _ := Subtype.ext (mul_add ..)
    map_smul' _ _ := Subtype.ext (Matrix.mul_smul ..) }
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have l : L * x.val = z • x.val := congrArg Subtype.val hx.apply_eq_smul
  have c : L * x.val = x.val * R := x.prop
  refine ⟨z, ?_, ?_⟩
  · by_contra h
    refine hx.2 (Subtype.ext (((isUnit_iff_isUnit_det _).mpr (Ne.isUnit h)).mul_right_eq_zero.mp ?_))
    rw [sub_mul, Matrix.smul_mul, one_mul, l, sub_self]
  by_contra h
  refine hx.2 (Subtype.ext (((isUnit_iff_isUnit_det _).mpr (Ne.isUnit h)).mul_left_eq_zero.mp ?_))
  rw [mul_sub, Matrix.mul_smul, mul_one, ← c, l, sub_self]

/-- Constraint on real parts of residue eigenvalues. -/
def Residues (B : L.Base) (M : Matrix n n ℚ[X]) (s : Set ℝ) : Prop :=
  ∀ z ∈ B.poles, ∀ u : ℂ,
    (M.map (evQ z) - (evQ z (derivative B.line.d) * u) • 1).det = 0 → u.re ∈ s

/-- Canonical strip. -/
abbrev Canonical (B : L.Base) (M : Matrix n n ℚ[X]) : Prop :=
  Residues B M (Set.Ico 0 1)

variable {M K : Matrix n n ℚ[X]}

lemma Canonical.lt_one (h : Canonical B M) : Residues B M (Set.Iio 1) :=
  fun z hz u e => (h z hz u e).2

lemma Canonical.nonneg (h : Canonical B M) : Residues B M (Set.Ici 0) :=
  fun z hz u e => (h z hz u e).1

lemma Canonical.zero : Canonical B (0 : Matrix n n ℚ[X]) := by
  intro z hz u e
  have : u = 0 := by
    by_contra hu
    rw [Matrix.map_zero _ (map_zero _), zero_sub, ← neg_smul, det_smul, det_one, mul_one] at e
    exact pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (simple_pole hz) hu)) e
  rw [this, Complex.zero_re]
  exact ⟨le_rfl, zero_lt_one⟩

lemma Canonical.dual_lt (h : Canonical B M) : Residues B (-Mᵀ) (Set.Iio 1) := by
  intro z hz u e
  have eu := (h z hz (-u) (by
    rw [Matrix.map_neg _ (map_neg _), transpose_map] at e
    rw [← det_transpose, transpose_sub, transpose_smul, transpose_one,
      mul_neg, neg_smul, sub_neg_eq_add]
    rw [← neg_add', det_neg] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).1
  rw [Complex.neg_re, Left.nonneg_neg_iff] at eu
  exact eu.trans_lt zero_lt_one

lemma no_resonance (hM : Residues B M (Set.Iio 1)) (hK : Residues B K (Set.Ici 0))
    {z : ℂ} (hz : z ∈ B.poles) {N : ℕ} (hN : 0 < N) {Y : Matrix n n ℂ}
    (e : M.map (evQ z) * Y =
      Y * K.map (evQ z) + ((N : ℂ) * evQ z (derivative B.line.d)) • Y) :
    Y = 0 := by
  by_contra hy
  let c := evQ z (derivative B.line.d)
  have hc : c ≠ 0 := simple_pole hz
  have ei : (M.map (evQ z) - ((N : ℂ) * c) • 1) * Y = Y * K.map (evQ z) := by
    rw [sub_mul, e, Matrix.smul_mul, one_mul, add_sub_cancel_right]
  obtain ⟨v, hm, hk⟩ := shared_eigen hy ei
  let u := v / c
  have eu : evQ z (derivative B.line.d) * u = v := mul_div_cancel₀ _ hc
  have hlo : 0 ≤ u.re := hK z hz u (by rwa [eu])
  have hhi : ((N : ℂ) + u).re < 1 :=
    hM z hz _ (by rwa [mul_add, eu, add_smul, ← sub_sub, mul_comm _ (N : ℂ)])
  rw [Complex.add_re, Complex.natCast_re] at hhi
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact hhi.not_ge (hN'.trans (le_add_of_nonneg_right hlo))

/-- Intertwiner from K to M. -/
def Morphism (M K : Matrix n n ℚ[X]) (Y : Route B → Matrix n n ℂ) : Prop :=
  HasD Y (fun r => Y r * r.conn K - r.conn M * Y r)

variable {Y : Route B → Matrix n n ℂ}

open scoped Matrix.Norms.Operator in
omit [DecidableEq n] in
lemma Morphism.cleared_eq (hy : Morphism M K Y) (N : ℕ) (P : Matrix n n ℚ[X])
    (e : ∀ r : Route B, P.map r.ev = r.d ^ N • Y r) :
    B.line.d • P.map Polynomial.derivative = P * K - M * P +
      ((N : ℚ[X]) * derivative B.line.d) • P := by
  apply matrix_eq_of_routes B
  intro r
  have hd := (HasD.ev (B := B) (B.line.d ^ N)).smul hy
  simp_rw [map_pow, ← e] at hd
  rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_add _ (map_add _),
    Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
    Matrix.map_smul' _ _ _ (map_mul _), e, (HasD.eval_matrix P).unique hd r,
    smul_add]
  congr 1
  · rw [smul_comm, smul_sub (r.ev _)]
    unfold Route.conn conn
    rw [Matrix.mul_smul, Matrix.smul_mul,
      smul_inv_smul₀ r.d_ne, smul_inv_smul₀ r.d_ne,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  · have hp : B.line.d * derivative (B.line.d ^ N) =
        (N : ℚ[X]) * derivative B.line.d * (B.line.d ^ N) := by
      rw [derivative_pow, map_natCast]
      cases N with
      | zero => simp
      | succ N => rw [pow_succ, Nat.add_sub_cancel]; ring
    rw [← mul_smul, ← map_mul, hp, map_mul, map_pow, mul_smul]

/-- A single-valued horizontal intertwiner is polynomial. -/
theorem no_pole {S : Subalgebra ℚ (Route B → ℂ)}
    (pv : PV S) (mem : MatIn S Y) (hs : Single Y)
    (hy : Morphism M K Y)
    (hM : Residues B M (Set.Iio 1)) (hK : Residues B K (Set.Ici 0)) :
    ∃ P : Matrix n n ℚ[X], ∀ r : Route B, P.map r.ev = Y r := by
  obtain ⟨N,P,e⟩ := (mem.cleared pv hs).exists
  induction N generalizing P with
  | zero => exact ⟨P, by simpa using e⟩
  | succ N ih =>
    obtain ⟨Q,rfl⟩ := smul_of_pole (B := B) (P := P) (by
      intro z hz
      have a := congrArg (fun L => L.map (evQ z)) (hy.cleared_eq _ P e)
      beta_reduce at a
      rw [Matrix.map_smul' _ _ _ (map_mul _), (pole_iff _).mp hz, zero_smul,
        Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
        Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), map_mul, map_natCast,
        sub_add_eq_add_sub] at a
      exact no_resonance hM hK hz (Nat.succ_pos N) (sub_eq_zero.mp a.symm).symm)
    apply ih Q
    intro r
    have := e r
    rw [Matrix.map_smul' _ _ _ (map_mul _), pow_succ', mul_smul] at this
    exact smul_right_injective _ r.d_ne this

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
