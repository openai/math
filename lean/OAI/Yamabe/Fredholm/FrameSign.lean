module

public import OAI.Yamabe.Fredholm.LinearSign
public import OAI.Yamabe.Manifolds.Density.Frame

namespace OAI

/-! Frame sign conventions for bases and products. -/

public section

open Function
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

namespace Yamabe.Fredholm.LinearOrientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}

theorem cmap_frameBasis (e : (Fin n → ℝ) →L[ℝ] E) (he : Bijective e) :
    cmap e (standard n) = basis (Density.frameBasis e he) := by
  change cmap (Density.frameEquiv e he).toContinuousLinearMap (basis (Pi.basisFun ℝ (Fin n))) = _
  rw [cmap_coe, map_basis]; rfl

theorem sgn_frameBasis (o : LinearOrientation E) (e : (Fin n → ℝ) →L[ℝ] E) (he : Bijective e) :
    o.sgn e = ((basis (Density.frameBasis e he) /ₛ o : ℤˣ) : ℤ) := by
  rw [sgn_of_bijective _ he, cmap_frameBasis e he]

theorem sgn_ofCol_basis (o : LinearOrientation E) (b : Module.Basis (Fin n) ℝ E) :
    o.sgn (Density.ofCol b) = ((basis b /ₛ o : ℤˣ) : ℤ) := by
  have h := Density.ofCol_basis_bijective b
  have hb : Density.frameBasis (Density.ofCol b) h = b :=
    DFunLike.coe_injective ((Density.frameBasis_coe _ _).trans (Density.col_ofCol _))
  rw [sgn_frameBasis _ _ h, hb]

theorem sgn_castFrame (o : LinearOrientation E) (h : n = m) (e : (Fin n → ℝ) →L[ℝ] E) :
    o.sgn (Density.castFrame h e) = o.sgn e := by cases h; rfl

theorem sgn_realFrame : real.sgn Density.realFrame = 1 := by
  have hb : Density.frameBasis Density.realFrame Density.realFrame_bijective =
      Module.Basis.singleton (Fin 1) ℝ := by
    ext i
    rw [Density.frameBasis_coe, Density.col_realFrame]
    simp
  rw [sgn_frameBasis _ _ Density.realFrame_bijective, hb]
  simp [real]

private theorem both_bijective {e : (Fin n → ℝ) →L[ℝ] E}
    {f : (Fin m → ℝ) →L[ℝ] F} (h : Bijective (Density.append e f)) :
    Bijective e ∧ Bijective f := by
  have hp : Bijective (Prod.map e f) :=
    ((Density.splitAppend n m).bijective.of_comp_iff _).mp h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y hxy
    exact congrArg Prod.fst (hp.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (Prod.ext hxy rfl))
  · intro x
    obtain ⟨z, hz⟩ := hp.2 (x, 0)
    exact ⟨_, congrArg Prod.fst hz⟩
  · intro x y hxy
    exact congrArg Prod.snd (hp.1 (a₁ := (0, x)) (a₂ := (0, y)) (Prod.ext rfl hxy))
  · intro x
    obtain ⟨z, hz⟩ := hp.2 (0, x)
    exact ⟨_, congrArg Prod.snd hz⟩

theorem sgn_append (o : LinearOrientation E) (p : LinearOrientation F)
    (e : (Fin n → ℝ) →L[ℝ] E) (f : (Fin m → ℝ) →L[ℝ] F) :
    (prod o p).sgn (Density.append e f) = o.sgn e * p.sgn f := by
  by_cases h : Bijective (Density.append e f)
  · obtain ⟨he, hf⟩ := both_bijective h
    have hb : Density.frameBasis (Density.append e f) h =
        basisProd (Density.frameBasis e he) (Density.frameBasis f hf) := by
      apply DFunLike.coe_injective
      rw [Density.frameBasis_coe]
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro; rw [Density.col_append_castAdd, basisProd_castAdd, Density.frameBasis_coe]
      · intro; rw [Density.col_append_natAdd, basisProd_natAdd, Density.frameBasis_coe]
    rw [sgn_frameBasis _ _ h, sgn_frameBasis _ _ he, sgn_frameBasis _ _ hf,
      hb, ← prod_basis, SignEquiv.sdiv₂, Units.val_mul, Int.cast_mul]
  · rw [sgn_of_not_bijective _ h]
    by_cases he : Bijective e
    · rw [sgn_of_not_bijective _ (mt (Density.append_bijective _ _ he) h), mul_zero]
    · rw [sgn_of_not_bijective _ he, zero_mul]

theorem sgn_cons (o : LinearOrientation E) (e : (Fin n → ℝ) →L[ℝ] E) :
    (prod real o).sgn (Density.cons e) = o.sgn e := by
  rw [Density.cons_eq_append, sgn_castFrame, sgn_append, sgn_realFrame, one_mul]

end Yamabe.Fredholm.LinearOrientation

end

end OAI
