module

public import OAI.NumberTheory.Langlands.GlobalPull

/-!
# Comparison theorem

Promoting class-map data to a morphism to the global Weil group;
the version used for paper 2.
-/

public section

namespace OAI.NumberTheory.Langlands

open GW

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

/-- Data of candidate class maps, at the Galois levels suffices. -/
structure WeilCandidate where
  cl {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (ι : ClosureHom ℚ F) : ZF K ι →ₜ* IdeleClass F

variable {K}

namespace WeilCandidate

/-- Can match this element on all powers. -/
@[expose] def Good (C : WeilCandidate K) (x : TimeGroup K) : Prop :=
  ∃ w : GlobalWeil, TimeGroup.gal _ w = TimeGroup.gal K x ∧
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F) (n : ℕ)
      (y : ZF K ι), ZF.subtype K ι y = x ^ n →
      ∀ z : GW ι, ZF.subtype _ ι z = w ^ n →
        C.cl ι y = classArith ι z

/-- Criterion for a system of class maps. -/
structure Criterion (C : WeilCandidate K) : Prop where
  cl_map {F E : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    [Field E] [NumberField E] [IsGalois ℚ E] {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
    (a : MotionArc K ι ι') (x : ZF K ι') :
    C.cl ι (a.map x) = IdeleClass.norm a.f.base (C.cl ι' x)
  dense_gal : Dense (TimeGroup.gal K '' {x | C.Good x})
  generates {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F) :
    Dense (Subgroup.closure {y | C.Good (ZF.subtype K ι y)} : Set (ZF K ι))

end WeilCandidate

/-- Comparison with the global Weil group. -/
class WeilComparison : Prop where
  conjugate {D : Type} [Group D] (f g : D →* GlobalWeil)
    (hgal : ∀ x, TimeGroup.gal _ (f x) = TimeGroup.gal _ (g x))
    (hcl : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F)
      (x : D) (y z : GW ι), ZF.subtype _ ι y = f x → ZF.subtype _ ι z = g x →
      classArith ι y = classArith ι z) :
    ∃ w, TimeGroup.gal _ w = 1 ∧ ∀ x, f x = w * g x * w⁻¹
  lift {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    (C : WeilCandidate K) (h : C.Criterion) :
    ∃ P : MotionHom K GlobalWeilCompact,
      ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F),
        P.pullWeil ι = C.cl ι
  onto {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    (P : MotionHom K GlobalWeilCompact)
    (h : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F),
      Function.Surjective (P.pullWeil ι)) :
    Function.Surjective P.hom

/-- The criterion exactly characterizes the systems coming from the Weil group. -/
theorem WeilCandidate.criterion_iff [GlobalWeilLaws] [WeilComparison]
    (C : WeilCandidate K) :
    C.Criterion ↔
    ∃ P : MotionHom K GlobalWeilCompact,
      ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F),
        P.pullWeil ι = C.cl ι := by
  refine ⟨WeilComparison.lift C, ?_⟩
  rintro ⟨P, hP⟩
  have good (x : TimeGroup K) : C.Good x := by
    refine ⟨_, P.gal x, fun F _ _ _ ι n y hy z hz => ?_⟩
    rw [← hP, MotionHom.pullWeil_apply]
    congr 1
    apply ZF.subtype_injective
    rw [P.subtype_homF, hy, hz, map_pow]
  exact {
    cl_map := fun a x => by rw [← hP, ← hP, P.pullWeil_map]
    dense_gal := by simp [good, Set.range_eq_univ.mpr (TimeGroup.gal_surjective K)]
    generates := fun _ => by simp [good] }

theorem WeilComparison.motion_conjugate [WeilComparison] (P Q : MotionHom K GlobalWeilCompact)
    (h : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : ClosureHom ℚ F),
      P.pullWeil ι = Q.pullWeil ι) :
    ∃ w, TimeGroup.gal _ w = 1 ∧ ∀ x, P.hom x = w * Q.hom x * w⁻¹ := by
  apply WeilComparison.conjugate P.hom.toMonoidHom Q.hom.toMonoidHom
    (fun x => (P.gal x).trans (Q.gal x).symm)
  intro F _ _ _ ι x y z hy hz
  obtain ⟨x, rfl⟩ := (P.hom_mem_range _ _).mp ⟨_, hy⟩
  have : y = P.homF ι x := ZF.subtype_injective _ _ (hy.trans (P.subtype_homF _ _).symm)
  have : z = Q.homF ι x := ZF.subtype_injective _ _ (hz.trans (Q.subtype_homF _ _).symm)
  subst y z
  exact DFunLike.congr_fun (h _ ι) x

end OAI.NumberTheory.Langlands
