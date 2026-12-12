module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.NativeDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # Theorem E applicability check -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Arith.Local Matrix Groups

public theorem nativeCheck : NativeCheck := by
  intro geo h K _ n m u _ _ _ _ _ _ X hX he A j q hf
  choose D hj hq using hf.subquotient
  let Y : EtSys K m :=
    ⟨1, fun z => GeneralLinearGroup.map (stdEmb z.1) (A z.1 z.2)⟩
  let Z : EtSys K u :=
    ⟨1, fun z => GeneralLinearGroup.map (stdEmb z.1) (D z.1 z.2)⟩
  let J := j.map (algebraMap ℚ ℂ)
  let Q := q.map (algebraMap ℚ ℂ)
  have mop (p : Nat.Primes) : (stdEmb p) ∘ (algebraMap ℚ ℚ_[p]) = algebraMap ℚ ℂ := by
    ext
    simp
  have j' : Z.IsHom (et X) J := by
    rw [RSys.isHom_top_iff]
    refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨j, rfl⟩, ?_⟩
    rintro ⟨p, σ⟩
    rw [et_T, ← he.map_rhoAdic]
    have := congrArg (Matrix.map · (stdEmb p)) (hj p σ).symm
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, mop] at this
    exact this
  have q' : Z.IsHom Y Q := by
    rw [RSys.isHom_top_iff]
    refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨q, rfl⟩, ?_⟩
    rintro ⟨p, σ⟩
    have := congrArg (Matrix.map · (stdEmb p)) (hq p σ).symm
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, mop] at this
    exact this
  have hy : EtGeo geo K Y := by
    apply (etGeo_tensorClosed geo K).subquotient (etGeo_et hX)
    refine ⟨.of u, Z, J, Q, j', ?_, q', ?_⟩
    · obtain ⟨b,hb⟩ := minj_iff_leftInverse.mp hf.inj
      exact minj_of_leftInverse (C := b.map (algebraMap ℚ ℂ))
        (by rw [← Matrix.map_mul, hb, Matrix.map_one] <;> simp)
    · obtain ⟨b,hb⟩ := mulVec_surjective_iff_exists_right_inverse.mp hf.surj
      exact msurj_of_rightInverse (C := b.map (algebraMap ℚ ℂ))
        (by rw [← Matrix.map_mul, hb, Matrix.map_one] <;> simp)
  have hi := h.integralizable Y hy
  have loc (p : Nat.Primes) :
      ∃ a : GK K → Matrix m m ℤ_[p], Continuous a ∧
        ∀ σ, (a σ).map (stdEmbInt _) = (Y.T (p, σ)).val := by
    refine ⟨fun σ => Matrix.of fun k l => ⟨(A p σ).val k l, hf.integral p σ k l⟩,
      continuous_matrix (fun k l => ?_), fun _ => rfl⟩
    obtain ⟨a, hc, ha⟩ := hi.local_matrix p
    refine continuous_induced_rng.mpr ((hc.matrix_elem k l).congr fun σ => (stdEmb p).injective ?_)
    exact congrArg (fun M => M k l) (ha σ)
  obtain ⟨ρ,hc,hρ⟩ := exists_realize_of_local Y.T hi.mul loc
  refine ⟨ρ, ?_, hc, h.conclusion Y hy ρ hρ, hf.inj, hf.surj, ?_⟩
  · intro p σ
    ext k l
    apply (stdEmb p).injective
    exact congrArg (fun g => g.val k l) (hρ p σ).symm
  · intro p σ
    rw [← hρ]
    exact ⟨_, (j'.comm (p, σ)).symm, (q'.comm (p, σ)).symm⟩

end OAI.NumberTheory.Transcendence.MumfordTate.E
