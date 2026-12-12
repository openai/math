module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactShear
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMonodromy
public import OAI.NumberTheory.Transcendence.Groups.Spectrum

/-!
# Spectral shift

Moving nonpositive integers upwards one at a time.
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

variable {m n : Type} [Fintype m] [DecidableEq m]

/-- All eigenvalues nonpositive integers. -/
def Low (R : Matrix m m ℚ) : Prop :=
  ∀ z ∈ spectrum ℂ (R.map qc), ∃ a : ℕ, z = -(a : ℂ)

variable {R : Matrix m m ℚ}

lemma Low.trace (h : Low R) : R.trace ≤ 0 := by
  have t : qc R.trace = (R.map qc).trace := by rw [Matrix.trace, map_sum]; rfl
  have q (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≤ 0) : s.sum.re ≤ 0 := by
    induction s using Multiset.induction with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.sum_cons, Complex.add_re]
      exact add_nonpos (hs z (by simp)) (ih fun w hw => hs _ (by simp [hw]))
  have k : (qc R.trace).re ≤ 0 := by
    rw [t, Matrix.trace_eq_sum_roots_charpoly]
    refine q _ fun z hz => ?_
    obtain ⟨a,rfl⟩ := h z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      (isRoot_of_mem_roots hz))
    simp
  simp at k
  exact_mod_cast k

lemma Low.negative (h : Low R) (hn : ¬ IsNilpotent R) :
    ∃ a : ℕ, R.charpoly.IsRoot (-(a : ℚ) - 1) := by
  rw [← IsNilpotent.map_iff (f := (qc).mapMatrix)
    (Matrix.map_injective (qc).injective), nil_iff_spectrum] at hn
  obtain ⟨z,hz,ne⟩ := Set.not_subset.mp hn
  obtain ⟨_ | a, rfl⟩ := h z hz
  · simp at ne
  refine ⟨a,?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hz
  change (R.map qc).charpoly.IsRoot _ at hz
  rwa [Matrix.charpoly_map, show -((a+1 : ℕ) : ℂ) = qc (-(a : ℚ) - 1) by
    simp; ring, Polynomial.IsRoot, eval_map_apply, map_eq_zero] at hz

/-- Choose the rank-one projector onto a negative residual eigen-quotient.
The chosen column can lie in the image of the residue itself. -/
lemma Low.projector (h : Low R) (hn : ¬ IsNilpotent R)
    {b : Matrix n m ℚ} (hb : b * R = 0) :
    ∃ (a : ℕ) (E : Matrix m m ℚ), IsIdempotentElem E ∧ E.trace = 1 ∧
      E * R = (-(a : ℚ) - 1) • E ∧ b * E = 0 := by
  obtain ⟨a,ha⟩ := h.negative hn
  rw [← R.charpoly_transpose, isRoot_charpoly_iff] at ha
  obtain ⟨l,nl,hl⟩ := ha
  rw [mulVec_transpose] at hl
  have ne : l ᵥ* R ≠ 0 := by
    rw [hl]
    exact smul_ne_zero (by linarith [Nat.cast_nonneg (α := ℚ) a]) nl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let c := R *ᵥ Pi.single i ((l ᵥ* R) i)⁻¹
  have d : l ⬝ᵥ c = 1 := by
    unfold c
    rw [dotProduct_mulVec, dotProduct_single, mul_inv_cancel₀ hi]
  refine ⟨a,vecMulVec c l,?_,?_,?_,?_⟩
  · rw [IsIdempotentElem, vecMulVec_mul_vecMulVec, d, one_smul]
  · rw [trace_vecMulVec, dotProduct_comm, d]
  · rw [vecMulVec_mul, hl, vecMulVec_smul]
  · unfold c
    rw [mul_vecMulVec, mulVec_mulVec, hb, zero_mulVec, zero_vecMulVec]

lemma Low.shift (h : Low R) {E S : Matrix m m ℚ} {a : ℕ}
    (ht : E.trace = 1) (he : E * R = (-(a : ℚ) - 1) • E)
    (hq : (1 - E) * S = R * (1 - E))
    (hs : S * E = (-(a : ℚ)) • E) :
    Low S ∧ S.trace = R.trace + 1 := by
  constructor
  · have hp := congrArg (fun A => A.map qc) hq
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub _), cast_one] at hp
    intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, isRoot_charpoly_iff] at hz
    obtain ⟨v,nv,hv⟩ := hz
    by_cases hv' : (1 - E.map qc) *ᵥ v = 0
    · rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv'
      have he' := congrArg (fun A => A.map qc) hs
      rw [Matrix.map_mul, cast_smul, map_neg, map_natCast] at he'
      refine ⟨a, smul_left_injective ℂ nv ?_⟩
      dsimp only
      rw [← hv]
      conv_lhs => rw [hv', mulVec_mulVec, he', smul_mulVec, ← hv']
    · refine h z ?_
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, isRoot_charpoly_iff]
      exact ⟨_,hv', by rw [mulVec_mulVec, ← hp, ← mulVec_mulVec, hv, mulVec_smul]⟩
  · have e := congrArg Matrix.trace hq
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      trace_sub, trace_sub, trace_mul_comm E, trace_mul_comm R, hs, he,
      trace_smul, trace_smul, ht, smul_eq_mul, smul_eq_mul] at e
    linarith

lemma Low.sub [Fintype n] [DecidableEq n] (h : Low R)
    {S : Matrix n n ℚ} {d : Matrix m n ℚ} {c : Matrix n m ℚ}
    (hd : R * d = d * S) (hc : c * d = 1) :
    Low S := by
  have e := congrArg (fun A => A.map qc) hd
  rw [Matrix.map_mul, Matrix.map_mul] at e
  obtain ⟨p,hp⟩ := charpoly_dvd_of_injective e.symm
    (minj_of_leftInverse (cast_left hc qc))
  intro z hz
  apply h
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hp, IsRoot, eval_mul,
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero, zero_mul]

lemma low_scaled {e : ℕ} (h : Clears (R.map qc) e)
    (nonpos : ∀ z ∈ spectrum ℂ (R.map qc), z.re ≤ 0) :
    Low ((e : ℚ) • R) := by
  intro z hz
  rw [cast_smul, map_natCast, spectrum_smul] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨k,hk⟩ := h w hw
  have r : k ≤ 0 := by
    have t : (k : ℂ).re ≤ 0 := by
      rw [← hk]
      simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg e) (nonpos w hw)
    simpa using t
  simp only [hk]
  exact ⟨(-k).toNat, by exact_mod_cast (show k = -↑((-k).toNat) by omega)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
