module

public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Displacement into Galois at arbitrary time slices
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Reel
open LocalWeil

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [StabProjection K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {v : FinPlace F}


lemma shoot {z : ZF K e} {d : ℤ}
    (h : z ∈ placeSlice K e v ((d : ℝ) * Real.log v.q)) :
    ∃ g : AbsGal F, ∃ σ : AbsGal v.Comp,
      (AbsGal.degree _ σ).toAdd = d ∧
      g * ZF.gal K e z * g⁻¹ = v.toPlace.loc.galMap σ := by
  let P := Prolong.std K e (v : Place F)
  obtain ⟨t,x,r,m⟩ := h
  obtain ⟨u,a⟩ := (PlacePt.place_eq_place ..).mp (r.trans P.place.symm)
  let y : P.D := ⟨u*z*u⁻¹, by
    change ZF.subtype _ _ _ • P.pt = P.pt
    change ZF.subtype _ _ _ • x = x at m
    rw [map_mul,map_mul,map_inv,← a,mul_smul,inv_smul_smul,mul_smul,m]⟩
  refine ⟨ZF.gal K e u,toGalois _ (P.toWeil y), ?_, ?_⟩
  · have c : (P.time y).toAdd = (d : ℝ) * Real.log v.q := by
      rw [P.time_apply,← t]
      simp [y]
    have b := ntime_apply_na (P.toWeil y)
    rw [P.ntime_toWeil,c,v.resCard_comp] at b
    have nz := Real.log_pos (show 1 < (v.q : ℝ) from by
      rw [← v.resCard_comp]; exact_mod_cast one_lt_resCard _)
    have e := Int.cast_injective (mul_right_cancel₀ nz.ne' b)
    rw [degree_toGalois,e]
  · rw [P.toGalois_toWeil,show v.toPlace.loc = P.loc from rfl,P.galMap_toGal]
    simp [y]

end OAI.NumberTheory.Langlands.Reel
