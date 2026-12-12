module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactFront
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHRows

/-!
# Saturating embedded bases
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Matrix Groups
open Function (Injective)
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {R K : Type} [CommRing R] [CommRing K] [IsDomain R] [IsPrincipalIdealRing R]

public lemma splitOverPID (f : R →+* K) (hf : Injective f)
    (A : Matrix n m K) (full : ∃ L : Matrix m n K, L * A = 1)
    (den : ∃ d : Kˣ, ∃ P : Matrix n m R, P.map f = d.val • A) :
    ∃ Q : GL m K, ∃ B : Matrix n m R, ∃ C : Matrix m n R,
      C * B = 1 ∧ A * Q.val = B.map f := by
  obtain ⟨L,hL⟩ := full
  obtain ⟨d,P,e⟩ := den
  obtain ⟨U,hU⟩ := RH.exists_rows (matInr m n R * P)
  let C := matFst m n R * U.val * matInr m n R
  let B := matSnd m n R * U⁻¹.val * matInl m n R
  have hs : matInl m n R * (C * P) = U.val * (matInr m n R * P) := by
    have e' : (U.val * (matInr m n R * P)).toRows₂ = 0 := hU
    rw [show C = _ * _ from rfl, Matrix.mul_assoc, Matrix.mul_assoc, matFst_mul,
      matInl, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← e', fromRows_toRows]
  have hp : B * (C * P) = P := by
    unfold B
    rw [Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹.val,
      Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc, matSnd_mul_matInr, Matrix.one_mul]
  have ha : B.map f * (C.map f * A) = A := by
    apply MulAction.injective d
    change d.val • (B.map f * (C.map f * A)) = d.val • A
    rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← e, ← Matrix.map_mul, ← Matrix.map_mul, hp]
  have t : (L * B.map f) * (C.map f * A) = 1 := by rw [Matrix.mul_assoc, ha, hL]
  let Q : GL m K := ⟨_, _, t, mul_eq_one_comm.mp t⟩
  have he : A * Q.val = B.map f := by
    rw [← ha, Matrix.mul_assoc]
    rw [show (C.map f * A) = Q⁻¹.val from rfl, Units.inv_mul, Matrix.mul_one]
  refine ⟨Q,B,C, Matrix.map_injective hf ?_,he⟩
  dsimp
  rw [Matrix.map_mul, ← he, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero f) (map_one f)]
  exact Q.inv_mul

public lemma exists_fits (b : Matrix n m ℚ)
    (hb : Injective (b.map (algebraMap ℚ ℂ)).mulVec)
    (G : GL n ℚ) : ∃ Z : Subbasis m n, Z.Fits b G := by
  have hi : Injective b.mulVec := by
    intro x y h
    have e := hb (a₁ := algebraMap ℚ ℂ ∘ x) (a₂ := algebraMap ℚ ℂ ∘ y)
      (by ext i; rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, h])
    exact funext fun i => (algebraMap ℚ ℂ).injective (congrFun e i)
  let A := G⁻¹.val * b
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun i : n × m => A i.1 i.2)
  choose p hp using hd
  obtain ⟨Q,B,C,c,h⟩ := splitOverPID (algebraMap ℤ ℚ)
    (FaithfulSMul.algebraMap_injective ..) A
    (minj_iff_leftInverse.mp (minj_mul (minj_gl _) hi))
    ⟨(IsLocalization.map_units ℚ d).unit, of (fun i j => p (i,j)),
      Matrix.ext fun i j => (hp (i,j)).trans (Algebra.smul_def ..)⟩
  refine ⟨⟨Q,B,C⟩,c,?_⟩
  rw [← h]
  change b * Q.val = G.val * ((G⁻¹.val * b) * Q.val)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
