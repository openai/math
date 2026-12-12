module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Log
public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Semi

/-!
# Jac realization from logarithmic input

Assembles the components of the Jac proof:

* DiskIntegral + Log: scalar logarithmic period classes give moderate
  scalar path cocycles.
* Develop: vectorize, clear denominators, exponentiate to a holomorphic
  map, identify pushforward.
* Semi: algebraicity, using Chow and (at missing points) meromorphic
  extension.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Cell Betti Analytic

variable {U X D : SchFT qbar} {d : D ⟶ U} {j : U ⟶ X}

lemma integerSpan [HBFinite] (d : D ⟶ U) : IntegerSpan (d.an qfiber) where
  fin := Module.Finite.equiv (pairB qfiber ℚ 1 d)
  span := by
    rintro x -
    obtain ⟨x,rfl⟩ := (pairB qfiber ℚ 1 d).surjective x
    have hx : x ∈ Submodule.span ℚ (Set.range ((pair d).castB qfiber 1 ℤ ℚ)) := by
      have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
      rw [span_castB]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      exact Submodule.subset_span ⟨_, (pairS_postS (SFT.anFunctor qfiber) ℤ d
        (Int.castAddHom ℚ) y).symm⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

def arcC (d : D ⟶ U) {x y} (p : Path (d.an qfiber x) (d.an qfiber y)) :
    Module.Dual ℂ ((pair d).HB qfiber ℂ 1) where
  toFun c := relValue (d.an qfiber) p (pairB qfiber ℂ 1 d c)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' _ _ := by rw [map_smul, relValue_smul]; rfl

lemma arcC_castB (d : D ⟶ U) {x y} (p : Path (d.an qfiber x) (d.an qfiber y)) (a) :
    arcC d p ((pair d).castB qfiber 1 ℚ ℂ a) =
      (arc (d.an qfiber) p (pairB qfiber ℚ 1 d a) : ℂ) := by
  change relValue (d.an qfiber) p _ = _
  rw [show pairB qfiber ℂ 1 d ((pair d).castB qfiber 1 ℚ ℂ a) =
    (relPost (d.an qfiber) (algebraMap ℚ ℂ).toAddMonoidHom).H 1 (pairB qfiber ℚ 1 d a)
    from pairS_postS (SFT.anFunctor qfiber) ℚ d (algebraMap ℚ ℂ).toAddMonoidHom a,
    relValue_post]
  rfl

variable {G : AGp (Sp ℂ)} {g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber}

lemma moderate_rep [IsOpenImmersion j.hom] {P}
    (hg : HodgeCondition P g) (hl : LogInput P j) :
    ∃ z, Moderate j z ∧ Rep g z := by
  apply vector_rep
  intro ℓ
  obtain ⟨hd,h⟩ := hl
  obtain ⟨c,hc,he⟩ := hg ℓ
  obtain ⟨z,hz,e⟩ := logPeriods_le (h c hc)
  exact ⟨z,hz, fun x y p => (e x y p).trans (he _ (arcC d p) (arcC_castB d p))⟩

theorem Realization.assemblyStep [AGp.ExpTheory] [AGp.GeometryTheory]
    [AlgebraizeMap] [HBFinite] : Realization where
  compact hu hG hr hg hl := by
    obtain ⟨z,hz,h⟩ := moderate_rep hg hl
    exact compact_map hu (integerSpan _) hG hz h hr
  semi hu hr hg hw hl := by
    have := hu.pair.openImm
    obtain ⟨z,hz,h⟩ := moderate_rep hg hl
    exact semi_map hu (integerSpan _) hz h hw hr

end OAI.NumberTheory.Transcendence.MixedTate.Jac
