module

public import OAI.NumberTheory.Langlands.MoveArch
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
import OAI.NumberTheory.Langlands.IdeleClass.Single
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties

/-!
# Archimedean uniqueness by testing Picard after base change
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.NumberField Langlands.LocalWeil Langlands.GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [HasPicard K] [FullLocalPicard K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} (P : Prolong K ι v)

lemma Prolong.picard_injOn (hv : absDegree v.Comp = 2) :
    Set.InjOn (picard K ι) P.D := by
  rw [← P.range_locInf]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  rw [FullLocalPicard.picard_inf, FullLocalPicard.picard_inf] at h
  have h' := IdeleClass.single_injective (Place.infinite v) h
  obtain ⟨x,rfl⟩ := surjective_ofComplex hv x
  obtain ⟨y,rfl⟩ := surjective_ofComplex hv y
  have he := archEmb_classArith_complex hv x
  rw [h', archEmb_classArith_complex hv, inv_inj] at he
  rw [Units.ext he]

variable [FullLocalMoveArch K]
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : InfinitePlace E} (Q : Prolong K ι' w)

theorem Prolong.locInf_unique_of_picard
    (b : LocalArc P Q) (hw : absDegree w.Comp = 2)
    (f : LocalWeil v.Comp →* ZF K ι)
    (hf : ∀ x, f x ∈ P.D)
    (hgal : ∀ x, ZF.gal K ι (f x) = P.loc.galMap (toGalois _ x))
    (ht : ∀ x y, b.a.map y = f (LocalWeil.map b.g b.continuous x) →
      picard K ι' y = IdeleClass.single w (classArith _ x)) :
    ∃ c : ℂˣ, ‖(c : ℂ)‖ = 1 ∧ ∀ x,
      f x = P.locInf (ofComplex _ c * x * (ofComplex _ c)⁻¹) := by
  apply P.locInf_unique f hf hgal
  intro z
  obtain ⟨y, hy⟩ : f (ofComplex _ z) ∈ Set.range b.a.map := by
    rw [b.a.mem_range_map, hgal, toGalois_ofComplex, map_one]
    exact ⟨1,map_one _⟩
  let x := ofComplex w.Comp (b.g.archTwistUnits z)
  have e : LocalWeil.map b.g b.continuous x = ofComplex _ z := by
    rw [map_ofComplex, b.g.archTwistUnits_involutive b.continuous]
  have hy' : y ∈ Q.D := by rw [← b.map_mem_iff, hy]; exact hf _
  rw [← hy, ← e, ← b.strictArch_of_complex hw]
  congr 1
  apply Q.picard_injOn hw hy' (Q.locInf_mem x)
  rw [ht x y (by rwa [e]), FullLocalPicard.picard_inf]
