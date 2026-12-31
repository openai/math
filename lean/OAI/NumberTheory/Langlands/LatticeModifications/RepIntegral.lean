module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shear

/-!
## The split basis is integral at good primes
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Matrix _root_.NumberField

lemma Rep.whole_inv {K ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedField K] [IsUltrametricDist K]
    {g : GL ι K} (hg : Whole g) (h : ‖g.val.det‖ = 1) : Whole g⁻¹ := by
  intro i j
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    norm_mul, norm_inv, h, inv_one, one_mul]
  let R := (integers K).toSubring
  let a : Matrix ι ι R := of fun i j => ⟨_, hg i j⟩
  rw [show g.val = R.subtype.mapMatrix a from rfl, ← RingHom.map_adjugate]
  exact (a.adjugate i j).property

namespace FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

lemma same_shearP (h : ¬p.val ∣ S.conductor) :
    Same (S.shearP p) 1 := by
  simpa [Same] using (S.whole_shearP p h).symm

variable {p} (v : AbovePrime S.E p)

lemma whole_Bv : Whole (S.Bv v) := by
  intro i j
  rw [Bv, GeneralLinearGroup.map_apply, Place.norm_algebraMap, B_apply]
  split
  · apply v.val.abv_int_le_one (⟨_, ?_⟩ : 𝓞 S.E)
    change IsIntegral ℤ (S.idxEmb _ _)
    apply IsIntegral.map
    rw [Rep.basis, Module.Basis.reindex_apply, integralBasis_apply]
    exact (RingOfIntegers.basis F _).property
  · simp

lemma det_Bv (h : ¬(p.val : ℤ) ∣ discr F) : ‖(S.Bv v).val.det‖ = 1 := by
  let f := algebraMap S.E v.val.Comp
  have hd : ‖(discr F : v.val.Comp)‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[p.val] v.val.Comp), norm_algebraMap']
    exact le_antisymm (IsUltrametricDist.norm_intCast_le_one ..)
      (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp h))
  have hd' : ‖f (S.coeff.val.det)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← norm_pow, ← map_pow]
    change ‖f (S.cols.det ^ 2)‖ = _
    rw [cols_det_sq, map_intCast, hd]
  change ‖(f.mapMatrix S.B.val).det‖ = _
  rw [← RingHom.map_det]
  simp [B, Rep.det_blocksL, hd']

lemma same_Bv (h : ¬(p.val : ℤ) ∣ discr F) : Same (S.Bv v) 1 := by
  simpa only [Same, inv_one, one_mul, mul_one] using
    And.intro (Rep.whole_inv (S.whole_Bv v) (S.det_Bv v h)) (S.whole_Bv v)

end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
