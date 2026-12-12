module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTest
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Making a screen
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Function (Surjective)

variable {T : Type} [Fintype T] [DecidableEq T]


lemma extend (M : Matrix Windows T ℚ) (h : Surjective M.mulVec) :
    ∃ (n : ℕ) (q : Matrix (Axes (Fin n)) T ℚ) (e : Matrix T (Axes (Fin n)) ℚ),
      q * e = 1 ∧ e * q = 1 ∧ ∀ i j, q (Windows.row i) j = M i j := by
  let f := M.mulVecLin
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  have hex : Function.Exact f.ker.subtype f :=
    fun x => ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  obtain ⟨c, -, hc⟩ := hex.splitSurjectiveEquiv f.ker.subtype_injective ⟨g,hg⟩
  let n := Module.finrank ℚ f.ker
  let e : (T → ℚ) ≃ₗ[ℚ] (Axes (Fin n) → ℚ) :=
    c ≪≫ₗ LinearEquiv.prodComm .. ≪≫ₗ
      LinearEquiv.prodCongr (.refl ..) (Module.finBasis ℚ f.ker).equivFun ≪≫ₗ
      (LinearEquiv.sumArrowLequivProdArrow ..).symm ≪≫ₗ
      LinearEquiv.funCongrLeft _ _ (Windows.equiv _).symm
  have he x i : e x (Windows.row i) = (c x).2 i := by
    cases i <;> rfl
  refine ⟨n, LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · intro i j
    rw [LinearMap.toMatrix'_apply]
    refine (he _ _).trans ((congrFun (LinearMap.congr_fun hc.symm _) i).trans ?_)
    change (M *ᵥ Pi.single j 1) i = _
    rw [mulVec_single_one]
    rfl


lemma exists_denom {ι : Type} [Finite ι] (v : ι → ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i, ∃ z : ℤ, (z:ℚ) = d * v i := by
  obtain ⟨⟨d,hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  refine ⟨d, nonZeroDivisors.coe_ne_zero ⟨d,hd⟩, fun i => ?_⟩
  obtain ⟨z,hz⟩ := h i
  exact ⟨z, hz.trans (zsmul_eq_mul ..)⟩

set_option backward.isDefEq.respectTransparency false in
public lemma exists_frame (M : Matrix Windows T ℚ)
    (h : Surjective (M.map (algebraMap ℚ ℂ)).mulVec)
    (xs : T → ℚ) (K : Matrix T T ℚ) :
    ∃ (n : ℕ) (S : Screen T (Fin n)) (d : ℤ) (v : T → ℤ) (k : Matrix T T ℤ),
      d ≠ 0 ∧
      (S.Q ℂ).submatrix Windows.row id =
        ((d:ℂ)^2)⁻¹ • M.map (algebraMap ℚ ℂ) ∧
      Int.castRingHom ℂ ∘ v = (d:ℂ) • (algebraMap ℚ ℂ ∘ xs) ∧
      k.map (Int.castRingHom ℂ) = (d:ℂ) • K.map (algebraMap ℚ ℂ) := by
  obtain ⟨n,q,e,hqe,heq,hq⟩ := extend M ((surjective_mulVec_map_iff ..).mp h)
  obtain ⟨d, hd, hs⟩ := exists_denom (Sum.elim xs (Sum.elim (Function.uncurry K) (Function.uncurry e)))
  choose z hz using hs
  have hd' : (d:ℚ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd)
  let S : Screen T (Fin n) := {
    q := ((d:ℚ)^2)⁻¹ • q
    e := (d:ℚ)^2 • e
    qe := by rw [smul_mul, Matrix.mul_smul, smul_smul, hqe, inv_mul_cancel₀ hd', one_smul]
    eq_ := by rw [smul_mul, Matrix.mul_smul, smul_smul, heq, mul_inv_cancel₀ hd', one_smul]
    integral i j := ⟨d * z (.inr (.inr (i,j))), by
      rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, hz, sq, mul_assoc]
      rfl⟩
  }
  refine ⟨n,S,d,z ∘ Sum.inl,Matrix.of (fun i j => z (.inr (.inl (i,j)))), hd, ?_, ?_, ?_⟩
  · ext i j
    simp [Screen.Q, S, hq]
  · ext i
    simpa using congrArg (algebraMap ℚ ℂ) (hz (.inl i))
  · ext i j
    simpa using congrArg (algebraMap ℚ ℂ) (hz (.inr (.inl (i,j))))

end OAI.NumberTheory.Transcendence.MumfordTate.B
