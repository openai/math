module

public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
import Mathlib.Data.Rat.Encodable

/-!
# Displacements from a running logarithmic derivative

A variant of the common-space displacements in the paper "Exponential independence
over period fields". This variant uses only **near**, not far islands: a moving
log-derivative minpoly in place of divisor sweep, and nonlinear padding (later in
the argument).

Here is the displacement construction and how it will be used.

* Each position `l` has an argument space consisting of lanes (`A`: lanes `0` through `e`,
  `B`: lanes `0` through `e-1`), each a monomial space.
  Each argument space maps to a common displacement space by an integer matrix.
* Put `χ` for a track of this space that is mute in phase B.
  The component tagged `χ` of the displacement of lane `i` monomial `m` is
  * in A: `y^l w^i x^m`
  * in B: zero.
  Thus certain row probes on A arguments will be available with a choice
  subject to a varying constraint on their lane `e`
  (from `w^e = (u/d)(x) · (w^i)_i`). This specific constraint enables
  choice of padding with a redundancy gain when translated.
* Another requirement: after an injective evaluation of the displacement space,
  displacements should be compatible with small coefficients and exponential
  translation. Just using `χ` has no reason to work since `w` needn't be small.
  Instead fix a generic small scalar `t`. The other directions/tracks/tags are `η_j` (times
  `(t-w)t^j` under evaluation) and `ψ_j` (evaluate via
  `f ↦ t^(e+1+j) f - t^j D f`). For A add `η_j` components solving to replace
  `w^i` by `t^i` in evaluated displacement. For B put `y^l x^m` in `ψ_i` and
  `-l y^l x^m` in `η_i`, which also eliminates `w` after evaluation, since
  `D y^l = l w y^l`.
* After expanding against the basis `w^j`, each tag component (before evaluation)
  uses a common denominator and degrees `≤ J' = J+O(N+1)` where `J` is the argument
  space degree and `N` bounds positions. With these coordinates we have the desired
  integer matrices. By design the total ranks available in one slot (one position A,
  `2e` positions B) will be very large compared to this displacement space.

This file: definitions of displacement matrices (`matA`, `matB`), basic lookup
formula, evaluation properties. In later files we prove their finite-field properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness

open Matrix MvPolynomial PolyAction

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}

/-- Polynomial coordinates of `d(x) w^i`. -/
def seed (i : Fin (H.e + 1)) : Fin H.e → MvPolynomial (Coord ι ν) ℤ :=
  Fin.lastCases H.u (fun t => Pi.single t H.d) i

@[simp] lemma seed_top : H.seed (Fin.last _) = H.u := by simp [seed]

@[simp] lemma seed_low (t : Fin H.e) : H.seed t.castSucc = Pi.single t H.d := by simp [seed]

/-- Degree bound for fixed polynomials. -/
def dBase : ℕ :=
  max H.d.totalDegree (max
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.seed i j).totalDegree)
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.c i j).totalDegree))

/-- Displacement space degree. -/
def deg (J N : ℕ) : ℕ :=
  J + (N + 1) * H.dBase

/-- One tag's worth of displacement space. -/
abbrev Track (J N : ℕ) :=
  Fin H.e × Mon (Coord ι ν) (H.deg J N)

/-- Displacement space. -/
abbrev Space (J N : ℕ) :=
  Option (Fin H.e ⊕ Fin H.e) × H.Track J N

abbrev ArgA (J : ℕ) := Fin (H.e + 1) × Mon (Coord ι ν) J

abbrev ArgB (J : ℕ) := Fin H.e × Mon (Coord ι ν) J

/-- Polynomial coordinates for `d^(N+1) y^l w^i x^m`. -/
def runP (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) (r : Fin H.e) :
    MvPolynomial (Coord ι ν) ℤ :=
  monomial m.val 1 * (H.d ^ (N-l) * ((H.c ^ l) *ᵥ H.seed i) r)

private lemma totalDegree_running (l : ℕ) (i : Fin (H.e+1)) (r : Fin H.e) :
    (((H.c ^ l) *ᵥ H.seed i) r).totalDegree ≤ (l+1) * H.dBase := by
  induction l generalizing r with
  | zero =>
    rw [pow_zero, one_mulVec, zero_add, one_mul, dBase]
    refine le_max_of_le_right (le_max_of_le_left ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ r) le_rfl)
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec, Nat.add_comm (l+1) 1, add_mul, one_mul]
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (ih j))
    unfold dBase
    refine le_max_of_le_right (le_max_of_le_right ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ r) (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)

lemma totalDegree_runP {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (r : Fin H.e) :
    (H.runP N l i m r).totalDegree ≤ H.deg J N := by
  unfold runP deg
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans m.le) ?_)
  rw [show N+1 = (N-l) + (l+1) by omega, add_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (le_max_left ..)))
    (H.totalDegree_running ..))

/-- One-track column: representation of `y^l w^i x^m`. -/
def column (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.Track J N → ℤ :=
  fun p => coeffVec _ (H.runP N l i m p.1) p.2

variable {R : Type*} [CommRing R]

/-- One-track probe at a point. -/
def probe (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.Track J N → R :=
  fun p => b p.1 * evalVec _ z p.2

/-- Readout formula. -/
lemma probe_dot_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l i m p : R)) =
      (aeval z H.d ^ (N-l) *
        ((b ᵥ* (H.c.map (aeval z) ^ l)) ⬝ᵥ (aeval z ∘ H.seed i))) *
      evalVec J z m := by
  rw [dotProduct, Fintype.sum_prod_type, ← dotProduct_mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [probe, column, mul_assoc, ← Finset.mul_sum]
  have hs : (∑ i', evalVec (H.deg J N) z i' * ↑(coeffVec _ (H.runP N l i m r) i')) =
      aeval z (H.runP N l i m r) := by
    change (evalVec (H.deg J N) z ⬝ᵥ _) = _
    rw [dotProduct_comm]
    exact map_coeffVec_dotProduct (Int.castRingHom R) z (H.totalDegree_runP hl i m r)
  rw [hs, runP, map_mul, aeval_monomial, map_one, one_mul, map_mul, _root_.map_pow]
  let f := (aeval z (R := ℤ)).toRingHom
  rw [show aeval z (((H.c ^ l) *ᵥ H.seed i) r) = _ from f.map_mulVec _ _ _, Matrix.map_pow]
  unfold f evalVec
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  ring

lemma aeval_seed_low (z : Coord ι ν → R) (t : Fin H.e) :
    aeval z ∘ H.seed t.castSucc = Pi.single t (aeval z H.d) := by
  rw [seed_low]
  funext j
  simp [Pi.single_apply, apply_ite (aeval z)]

def fstLane : Fin H.e := ⟨0, H.e_pos⟩

lemma probe_dot_zero {l : ℕ} (hl : l ≤ N) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R)
    (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l 0 m p : R)) =
      (aeval z H.d ^ (N-l+1) * ((b ᵥ* (H.c.map (aeval z) ^ l)) H.fstLane)) *
      evalVec J z m := by
  rw [probe_dot_column _ hl, show (0 : Fin (H.e+1)) = H.fstLane.castSucc from rfl,
    aeval_seed_low, dotProduct_single, pow_succ]
  ring

/-! ### Displacement matrices -/

def tagRow {R' : Type*} (χ : H.Track J N → R')
    (η ψ : Fin H.e → H.Track J N → R') :
    H.Space J N → R' :=
  fun p => p.1.elim χ (Sum.elim η ψ) p.2

def diff (i : Fin (H.e+1)) (j : Fin H.e) : Fin (H.e+1) :=
  ⟨i.val - 1 - j.val, by omega⟩

/-- Displacement at A position `l`. -/
def matA (J N l : ℕ) : Matrix (H.Space J N) (H.ArgA J) ℤ :=
  .of fun p im =>
    H.tagRow
      (H.column N l im.1 im.2)
      (fun j => if j.val < im.1.val then H.column N l (H.diff im.1 j) im.2 else 0)
      0
      p

/-- Displacement at B position `l`. -/
def matB (J N l : ℕ) : Matrix (H.Space J N) (H.ArgB J) ℤ :=
  .of fun p im =>
    H.tagRow
      0
      (Pi.single im.1 ((-(l:ℤ)) • H.column N l 0 im.2))
      (Pi.single im.1 (H.column N l 0 im.2))
      p

variable (χ : H.Track J N → R) (η ψ : Fin H.e → H.Track J N → R)

lemma row_matA (l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matA J N l).map (Int.castRingHom R))) (i,m) =
      χ ⬝ᵥ (fun p => (H.column N l i m p : R)) +
      ∑ j, if j.val < i.val then
        η j ⬝ᵥ (fun p => (H.column N l (H.diff i j) m p : R)) else 0 := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matA, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma row_matB (l : ℕ) (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matB J N l).map (Int.castRingHom R))) (i,m) =
      -(l:R) * (η i ⬝ᵥ (fun p => (H.column N l 0 m p : R))) +
      ψ i ⬝ᵥ (fun p => (H.column N l 0 m p : R)) := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matB, Pi.single_apply, ite_apply, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

/-! ### Evaluation -/

def wpowers : Fin H.e → ℂ := fun r => H.w ^ r.val

def evalTrack : H.Track J N → ℂ :=
  ((aeval x H.d ^ (N+1))⁻¹) • H.probe x H.wpowers

/-- Evaluation with parameter `t`. -/
def ev (t : ℂ) : H.Space J N → ℂ :=
  H.tagRow H.evalTrack
    (fun j => ((t-H.w) * t ^ j.val) • H.evalTrack)
    (fun j => t ^ (H.e+1+j.val) • H.evalTrack - t ^ j.val • (H.D ∘ H.evalTrack))

lemma wpowers_mul (l : ℕ) :
    H.wpowers ᵥ* (H.c.map (aeval x) ^ l) =
      (aeval x H.d * y) ^ l • H.wpowers := by
  have hone : H.wpowers ᵥ* (H.c.map (aeval x)) = (aeval x H.d * y) • H.wpowers := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, wpowers, H.y_mul]
    exact dotProduct_comm ..
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hone, smul_smul, ← pow_succ]

lemma wpowers_seed (i : Fin (H.e+1)) :
    H.wpowers ⬝ᵥ (aeval x ∘ H.seed i) = aeval x H.d * H.w ^ i.val := by
  induction i using Fin.lastCases with
  | last =>
    rw [seed_top, Fin.val_last, H.w_pow, dotProduct_comm]
    rfl
  | cast j =>
    rw [aeval_seed_low, dotProduct_single]
    exact mul_comm ..

lemma evalTrack_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.evalTrack ⬝ᵥ (fun p => (H.column N l i m p : ℂ)) =
      y^l * evalVec J x m * H.w ^ i.val := by
  rw [evalTrack, smul_dotProduct, smul_eq_mul, probe_dot_column _ hl, wpowers_mul,
    smul_dotProduct, smul_eq_mul, wpowers_seed, mul_pow,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ H.d_ne)]
  rw [pow_succ _ N, show aeval x H.d ^ N = aeval x H.d ^ (N-l) * aeval x H.d ^ l by
    rw [← pow_add, Nat.sub_add_cancel hl]]
  ring

private lemma telescope {n m : ℕ} (h : n ≤ m) (a w t : ℂ) :
    a * w^n +
      (∑ j : Fin m, if j.val < n then
        ((t-w) * t^j.val) * (a * w^(n-1-j.val)) else 0) =
    a * t^n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j < n then ((t-w) * t^j) * (a * w^(n-1-j)) else 0),
    ← Finset.sum_filter, show {j ∈ Finset.range m | j < n} = Finset.range n by
      ext; simp; omega, ← eq_sub_iff_add_eq',
    ← mul_sub, ← geom_sum₂_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Compatibility with evaluation required for comparison (A positions). -/
lemma ev_matA {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matA J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val * evalVec J x m) := by
  rw [ev, row_matA]
  simp only [smul_dotProduct, smul_eq_mul, evalTrack_column _ hl, diff]
  rw [telescope (Nat.le_of_lt_succ i.isLt)]
  ring

private lemma dyPow (l : ℕ) : H.D (y^l) = (l:ℂ) * H.w * y^l := by
  have : H.D y = H.w * y := (eq_div_iff H.y_ne).mp H.w_eq |>.symm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, H.D.leibniz, ih, this, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring

private lemma dDot {ι' : Type*} [Fintype ι'] (u : ι' → ℂ) (v : ι' → ℤ) :
    (H.D ∘ u) ⬝ᵥ (fun p => (v p : ℂ)) = H.D (u ⬝ᵥ (fun p => (v p : ℂ))) := by
  simp [dotProduct, H.D.leibniz, mul_comm]

/-- Compatibility with evaluation required for comparison (B positions). -/
lemma ev_matB {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matB J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val *
        ((t^(H.e+1) - (l:ℂ) * t) * evalVec J x m - H.D (evalVec J x m))) := by
  rw [ev, row_matB, sub_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, dDot, evalTrack_column _ hl, Fin.val_zero,
    pow_zero, mul_one]
  rw [H.D.leibniz, dyPow, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Injectivity of evaluation for generic parameter -/

lemma linearIndependent_scale {ι' : Type*} {v : ι' → ℂ}
    (h : LinearIndependent ℚ v) {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent ℚ (c • v) :=
  h.map' (LinearMap.mulLeft ℚ c) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))

lemma linearIndependent_evalTrack :
    LinearIndependent ℚ (H.evalTrack (J := J) (N := N)) := by
  unfold evalTrack
  refine linearIndependent_scale ?_ (inv_ne_zero (pow_ne_zero _ H.d_ne))
  have hmem : (aeval x (R:=ℚ)).range ≤ (argField x).toSubalgebra := by
    rw [aeval_range]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ..)
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨r,m⟩
  let p r := fromCoeffs (fun m => c (r,m))
  let b (r : Fin H.e) : argField x := ⟨aeval x (p r), hmem ⟨_, rfl⟩⟩
  have hb : b r = 0 := by
    apply Fintype.linearIndependent_iff.mp H.linearIndependent
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change aeval x (p i) * H.wpowers i = _
    rw [show p i = fromCoeffs _ from rfl, aeval_fromCoeffs, dotProduct, Finset.sum_mul]
    simp only [Algebra.smul_def, probe]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hz : p r = 0 := H.indep (by rw [map_zero]; exact congrArg Subtype.val hb)
  unfold p at hz
  simpa using congrArg (fun p => coeffVec _ p m) hz

private lemma triangular {α β : Type*} [Fintype α] [Fintype β]
    {v : β → ℂ} (hv : LinearIndependent ℚ v)
    (P : α × β → Polynomial ℂ) (n : α → ℕ) (inj : Function.Injective n)
    (hc : ∀ a b, (P (a,b)).coeff (n a) = v b)
    (hz : ∀ a b m, n a < m → (P (a,b)).coeff m = 0) :
    LinearIndependent ℚ P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h p
  by_contra hp
  let s := Finset.univ.filter fun q => c q ≠ 0
  obtain ⟨⟨a,b⟩, hmem, hmax⟩ :=
    s.exists_max_image (fun q => n q.1) ⟨p, by simpa [s]⟩
  apply (Finset.mem_filter.mp hmem).2
  refine Fintype.linearIndependent_iff.mp hv (fun b => c (a,b)) ?_ b
  have eqn := congrArg (fun f : Polynomial ℂ => f.coeff (n a)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero] at eqn
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at eqn
  · simpa only [hc] using eqn
  · intro a' _ hne
    apply Finset.sum_eq_zero
    intro b' _
    by_cases h' : c (a',b') = 0
    · rw [h', zero_smul]
    · rw [hz _ _ _ (lt_of_le_of_ne (hmax (a',b') (by simpa [s])) (inj.ne hne)), smul_zero]

private lemma specializeIndependent {α : Type*} [Fintype α]
    {P : α → Polynomial ℂ} (hp : LinearIndependent ℚ P)
    {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (fun i => (P i).eval t) := by
  classical
  let S := ⋃ c : {c : α → ℚ // c ≠ 0}, {t | (∑ i, c.val i • P i).IsRoot t}
  have hS : S.Countable := Set.countable_iUnion fun c =>
    (Polynomial.finite_setOfPred_isRoot (fun h => c.property
      (funext (Fintype.linearIndependent_iff.mp hp c.val h)))).countable
  obtain ⟨t,ht,h⟩ := Set.not_subset.mp (fun h => hs (hS.mono h))
  refine ⟨t, ht, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  by_contra hn
  apply h
  apply Set.mem_iUnion.mpr
  refine ⟨⟨c, fun hz => hn (congrFun hz i)⟩, ?_⟩
  change Polynomial.evalRingHom t (∑ i, c i • P i) = 0
  simp only [map_sum, map_rat_smul]
  exact hc

lemma exists_ev (J N : ℕ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (H.ev (J:=J) (N:=N) t) := by
  let n : Option (Fin H.e ⊕ Fin H.e) → ℕ :=
    fun o => o.elim 0 (Sum.elim (fun j => j.val+1) (fun j => H.e+1+j.val))
  let P : H.Space J N → Polynomial ℂ :=
    fun ap =>
      Polynomial.monomial (n ap.1) (H.evalTrack ap.2) -
      H.tagRow 0
        (fun j p => Polynomial.monomial j.val (H.w * H.evalTrack p))
        (fun j p => Polynomial.monomial j.val (H.D (H.evalTrack p))) ap
  have hp : LinearIndependent ℚ P := by
    apply triangular H.linearIndependent_evalTrack P n
    · rintro (_|j|j) (_|k|k) <;> simp [n] <;> omega
    · rintro (_|j|j) p <;> simp [P, n, tagRow, Polynomial.coeff_monomial]
    · rintro (_|j|j) p m h <;> simp [n] at h <;>
        simp [P, n, tagRow, Polynomial.coeff_monomial, Polynomial.coeff_C, h.ne] <;> omega
  obtain ⟨t,ht,h⟩ := specializeIndependent hp hs
  have he : H.ev t = fun i => (P i).eval t := by
    funext i
    rcases i with ⟨(_|j|j),p⟩ <;>
      simp [ev, P, n, tagRow, Polynomial.eval_monomial] <;> ring
  exact ⟨t,ht,he.symm ▸ h⟩

end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
