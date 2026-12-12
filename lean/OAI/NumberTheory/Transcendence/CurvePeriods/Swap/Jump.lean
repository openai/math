module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Link
public import OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Spec
import OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Restriction
import Mathlib.LinearAlgebra.Matrix.Integer


noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Swap

open Matrix NumberField Pace Arith Bridge

local notation "𝕚" => Int.castRingHom ℂ
local notation "𝕢" => algebraMap ℚ ℂ

/-! ## Two integral matrix facts -/

section

variable {a b τ : Type} [Fintype a] [Fintype b] [Fintype τ]

/-- Clear denominator. -/
lemma int_mat (M : Matrix a b ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : Matrix a b ℤ, B.map 𝕚 = (c : ℂ) • M.map 𝕢 := by
  refine ⟨M.den, Nat.pos_of_ne_zero M.den_ne_zero, M.num, ?_⟩
  ext i j
  change (M.num i j : ℂ) = M.den * (M i j : ℂ)
  rw [mul_comm]
  exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp (M.num_div_den i j)

/-- Simultaneous clearing. -/
lemma int_mats (M : τ → Matrix a b ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : τ → Matrix a b ℤ,
      ∀ t, (B t).map 𝕚 = (c : ℂ) • (M t).map 𝕢 := by
  obtain ⟨c, hc, B, hB⟩ := int_mat (Matrix.of fun i (j : b × τ) => M j.2 i j.1)
  refine ⟨c, hc, fun t => Matrix.of fun i j => B i (j,t), ?_⟩
  intro t
  ext i j
  exact congrArg (fun A => A i (j,t)) hB

omit [Fintype a] in
/-- Bound images of integral boxes by a constant factor. -/
lemma column_bound (B : Matrix a b ℤ) {c : ℕ}
    (h : ∀ i, ∑ j, (B i j).natAbs ≤ c)
    {t : Type} {V : ℕ} (y : Matrix b t ℤ) (hy : ∀ i j, (y i j).natAbs ≤ V)
    (i : a) (k : t) :
    ((B * y) i k).natAbs ≤ c * V := by
  rw [mul_apply]
  refine (Int.natAbs_sum_le ..).trans (le_trans ?_ (Nat.mul_le_mul_right _ (h i)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hy ..)

end

open Seed (Cells)

/-! ## Matching displacements -/

open MvPolynomial (C X)

variable {n : Type} {L s : ℕ}

def jumpMat (z : Jump L s n) : Matrix n (Cells L) ℤ :=
  Matrix.of fun i c => (z c i).val

lemma jumpMat_bound (z : Jump L s n) (i : n) (c : Cells L) :
    (jumpMat z i c).natAbs ≤ K L s := by
  have ⟨h₁,h₂⟩ := (z c i).property
  change (z c i).val.natAbs ≤ K L s
  omega

lemma exists_jump (B : Matrix n (Cells L) ℤ)
    (h : ∀ i c, (B i c).natAbs ≤ K L s) :
    ∃ z : Jump L s n, jumpMat z = B :=
  ⟨fun c i => ⟨B i c, by have := h i c; constructor <;> omega⟩, rfl⟩

def outerVars (j : n ↪ Lane L) : Matrix n (Samples L) (IntPoly L) :=
  Matrix.of fun i t => X (j i, t)

variable [Fintype n] {d : Type}

/-- Outer variable gets paired with displacements via an integral projection. -/
def outer (j : n ↪ Lane L) (P : Matrix n d ℤ) :
    Matrix d (Samples L) (IntPoly L) :=
  (P.map C)ᵀ * outerVars j

def overC (L : ℕ) : IntPoly L →+* Poly L :=
  MvPolynomial.map 𝕚

lemma overC_outer (j : n ↪ Lane L) (P : Matrix n d ℤ) :
    (outer j P).map (overC L) = ((P.map 𝕚).map C)ᵀ * (outerVars j).map (overC L) := by
  rw [outer, Matrix.map_mul, transpose_map]
  congr 2
  ext
  simp [overC]

variable {F : Type} [Field F] [NumberField F]
variable [Fintype d] [DecidableEq d] {A : Arm F d}

/-- Suffices to match jumps matrix-wise. -/
lemma displacement_vector {U V H : ℕ} [NeZero V]
    (S : Stage A L U V H) (σ : Emb) (x : Matrix d (Cells L) ℤ)
    (j : n ↪ Lane L) (P : Matrix n d ℤ) (T : Matrix n n ℂ) (z : Jump L s n)
    (ho : S.outer = outer j P)
    (h : P.map 𝕚 * A.cmp.mat (S.place σ) * x.map 𝕚 = Tᵀ * (jumpMat z).map 𝕚) :
    S.displacement σ x = vector j T z := by
  have hη : S.η = ((P.map 𝕚).map C)ᵀ * (outerVars j).map (overC L) := by
    rw [Stage.η, ho]
    exact overC_outer j P
  funext i
  rcases i with ⟨c|k, t⟩
  · rw [vector, Stage.displacement]
    simp only [fromRows_apply_inl]
    rw [hη, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.map_mul, ← Matrix.mul_assoc,
      h, Matrix.map_mul, transpose_mul, transpose_map, transpose_transpose, Matrix.mul_assoc]
    simp [mul_apply, outerVars, overC, jumpMat]
  · rfl

/-! ## Integral jump criterion -/

variable {i : RootI F}

lemma via_integral (hl : A.Lifted Loop.GatePrimitives i)
    (v : InfinitePlace F)
    {τ : Type} [Finite τ] {views : Emb → τ → Prop}
    {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ}
    (good : ∀ σ t, views σ t → RootI.Good σ)
    (P : Matrix n d ℤ)
    (B : Matrix d n ℤ)
    (Z : τ → Matrix n d ℤ)
    (hB : P.map 𝕚 * A.cmp.mat v * B.map 𝕚 = hiᵀ)
    (hZ : ∀ σ t, views σ t →
      P.map 𝕚 * A.cmp.mat (i.move v σ) = (lo t)ᵀ * (Z t).map 𝕚) :
    AdmitsSwap d views hi lo := by
  obtain ⟨c,hc⟩ := Finite.exists_le fun i => ∑ j, (B i j).natAbs
  obtain ⟨e,he⟩ := Finite.exists_le fun x : τ × n => ∑ j, (Z x.1 x.2 j).natAbs
  apply admitsSwap_of_jump hl v (max c e)
  intro L s U V H _ b T hu hv j
  refine ⟨outer j P, good, ?_, ?_⟩
  · intro z
    refine ⟨B * jumpMat z, ?_, displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    · intro i k
      exact (column_bound B (c := max c e) (fun i => le_max_of_le_left (hc i))
        _ (jumpMat_bound z) i k).trans hu
    · rw [Stage.place_inclusion, Matrix.map_mul, ← Matrix.mul_assoc, hB]
  · intro σ t ht y hy
    obtain ⟨z,hz⟩ := exists_jump (Z t * y) (fun i k =>
      (column_bound (Z t) (c := max c e) (fun i => le_max_of_le_right (he (t,i)))
        _ hy i k).trans hv)
    refine ⟨z, displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    rw [hz, Matrix.map_mul, ← Matrix.mul_assoc, ← hZ σ t ht]; rfl

/-! ## Projection gives integral jump criterion -/

variable [DecidableEq n] {cmp : Comparison F n} {S : Marks F}

public lemma projected (hl : A.Lifted Loop.GatePrimitives i)
    (p : Projection A.cmp cmp) (D : KeyData i cmp S) :
    ∃ h l : ℕ, 0 < h ∧ 0 < l ∧
      AdmitsSwap d D.views (D.High h) (D.Low l) := by
  obtain ⟨a, ha, P, hP⟩ := int_mat p.mat
  obtain ⟨Q,hQ⟩ := p.exists_rightInverse
  obtain ⟨b, hb, B, hB⟩ := int_mat (Q * (D.r D.tilt)ᵀ)
  obtain ⟨l, hl₀, Z, hZ⟩ := int_mats fun t : S =>
    ((D.r t)ᵀ)⁻¹ * P.map (Int.castRingHom ℚ)
  refine ⟨a * b, l, Nat.mul_pos ha hb, hl₀,
    via_integral hl D.star (fun _ _ h => h.1) P B (fun t => Z t.2) ?_ ?_⟩
  · rw [hP, hB, Matrix.smul_mul, p.intertwine, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc p.mat, hQ, Matrix.one_mul,
      transpose_map, smul_smul, KeyData.High, Betti.chart, transpose_smul, transpose_mul,
      transpose_transpose, Nat.cast_mul]
  · intro σ t ht
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl₀.ne'
    have hm : (P.map (Int.castRingHom ℚ)).map 𝕢 = P.map 𝕚 := by
      ext
      exact map_intCast 𝕢 _
    have hu : IsUnit (D.r t.2)ᵀ := by rw [isUnit_transpose]; exact D.unit t.2
    rw [← ht.2, KeyData.Low, Betti.chart, transpose_smul, transpose_mul, transpose_transpose,
      Matrix.smul_mul, hZ, Matrix.mul_smul, inv_smul_smul₀ hl', Matrix.mul_assoc,
      ← transpose_map, ← Matrix.map_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu), Matrix.one_mul,
      hm, hP, Matrix.smul_mul, p.intertwine, Matrix.mul_smul]

end Swap

public theorem GateKeyFromArm.assemblyStep (bridge : Bridge.KeyFromSwap) :
    GateKeyFromArm := by
  intro F _ _ i d _ _ A hl n _ _ cmp p S D
  obtain ⟨h,l,hh,hl,swap⟩ := Swap.projected hl p D
  exact bridge D hh hl swap

end OAI.NumberTheory.Transcendence.CurvePeriods
