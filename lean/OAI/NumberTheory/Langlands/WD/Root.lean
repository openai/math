module

public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.AbsoluteIndices
import OAI.NumberTheory.Langlands.Jordan.WeightFunction

/-! Taking a root of arithmetic Frobenius. -/

public section

namespace OAI.NumberTheory.Langlands

open WeilDegree Module

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]
  {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

namespace WD

theorem exists_frobRoot (D : WD k (LocalWeil K)) (hp : (resChar K).val = p)
    (σ : LocalWeil K) (hσ : 0 < deg σ) :
    ∃ F : End k D, F ^ (absResDegree K * (deg σ).toNat) = D.r.ρ σ ∧
      F * D.N = (p : k) • (D.N * F) ∧
      IsUnit F ∧ ∀ C, Commute (D.r.ρ σ) C → Commute F C := by
  have hu : IsUnit (D.r.ρ σ) := (Group.isUnit σ).map D.r.ρ
  have hd := Nat.mul_pos (absResDegree_pos K) (show 0 < (deg σ).toNat by omega)
  obtain ⟨F, hF, hc, hN⟩ := Jordan.exists_root hu p _ (Fact.out : p.Prime).one_lt hd
  refine ⟨F, hF, hN _ ?_, ?_, hc⟩
  · have he : q (LocalWeil K) = p ^ absResDegree K := by
      exact (resCard_eq_resChar_pow K).trans (by rw [hp])
    refine LinearMap.ext fun x => (D.relation σ x).trans ?_
    rw [he, Nat.cast_pow, LinearMap.smul_apply, pow_mul, ← zpow_natCast _ (deg σ).toNat,
      Int.toNat_of_nonneg hσ.le]
    rfl
  · exact (isUnit_pow_iff hd.ne').mp (hF.symm ▸ hu)

theorem exists_frobRoot_matrix (D : WD k (LocalWeil K)) (hp : (resChar K).val = p)
    (σ : LocalWeil K) (hσ : 0 < deg σ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι k D) :
    ∃ F : Matrix ι ι k, F ^ (absResDegree K * (deg σ).toNat) = LinearMap.toMatrix b b (D.r.ρ σ) ∧
      F * LinearMap.toMatrix b b D.N = (p : k) • (LinearMap.toMatrix b b D.N * F) ∧
      IsUnit F := by
  let m := LinearMap.toMatrixAlgEquiv b
  obtain ⟨F, hF, hN, hu, -⟩ := D.exists_frobRoot hp σ hσ
  refine ⟨m F, ?_, ?_, hu.map m⟩
  · rw [← map_pow, hF]
    rfl
  · change m F * m _ = _ • (m _ * m F)
    rw [← map_mul, ← map_mul, hN, map_smul]

end WD
end OAI.NumberTheory.Langlands
