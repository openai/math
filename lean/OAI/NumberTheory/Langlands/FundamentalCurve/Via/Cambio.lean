module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Strings

/-! Conjugating columns by an antiunitary. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Via
open scoped ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) {ι ν : Type} [Fintype ι] [Fintype ν]

def cambio : Col ι H ≃ₗᵢ⋆[ℂ] Col ι H where
  toFun x := WithLp.toLp _ (fun i => J (x i))
  invFun x := WithLp.toLp _ (fun i => J.symm (x i))
  left_inv _ := PiLp.ext fun _ => J.left_inv _
  right_inv _ := PiLp.ext fun _ => J.right_inv _
  map_add' _ _ := PiLp.ext fun _ => map_add ..
  map_smul' _ _ := PiLp.ext fun _ => map_smulₛₗ ..
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact congrArg _ (Finset.sum_congr rfl (fun i _ => congrArg (·^2) (J.norm_map (x i))))

theorem cambio_apply (x : Col ι H) (i) : cambio J x i = J (x i) := rfl

theorem cambio_mix (a : Matrix ν ι ℂ) (x) :
    cambio J (mix (a.map (starRingEnd ℂ)) x) = mix a (cambio J x) := by
  refine PiLp.ext fun i => ?_
  simp only [cambio_apply, mix_apply, Matrix.map_apply, map_sum, map_smulₛₗ]
  simp


theorem cambio_lines (f : H →L[ℂ] H) (c : ∀ x, J (f x) = f (J x)) (x : Col ι H) :
    cambio J (lines f x) = lines f (cambio J x) := PiLp.ext fun _ => c _

variable {G : Type*} (u : G → H →L[ℂ] H) (m : G → Matrix ι ι ℂ)
    (comm : ∀ g x, J (u g x) = u g (J x))

include comm in
theorem knot_cambio (x) :
    cambio J x ∈ knot u m ↔ x ∈ knot u (fun g => (m g).map (starRingEnd ℂ)) := by
  refine forall_congr' fun g => ?_
  rw [← cambio_lines J (u g) (comm g), ← cambio_mix, (cambio J).injective.eq_iff]

def retie (comm : ∀ g x, J (u g x) = u g (J x)) :
    knot u (fun g => (m g).map (starRingEnd ℂ)) ≃ₗ⋆[ℂ] knot u m where
  toFun x := ⟨_, (knot_cambio J u m comm _).mpr x.property⟩
  invFun x := ⟨(cambio J).symm x, (knot_cambio J u m comm _).mp (by
    rw [LinearIsometryEquiv.apply_symm_apply]; exact x.property)⟩
  left_inv _ := Subtype.ext ((cambio J).left_inv _)
  right_inv _ := Subtype.ext ((cambio J).right_inv _)
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smulₛₗ ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Via
