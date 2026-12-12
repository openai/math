module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.LocalRing.Length

/-! # Radicial fibers; rank formula; coheight under quasi-finite maps -/

@[expose] public section

open CategoryTheory Limits
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}}

/-- Radiciality along a subset. -/
def RadicialOver (f : X ⟶ Y) (D : Set Y) : Prop :=
  ∀ (K : Type u) [Field K] (a b : X.pt K), f a.support ∈ D → f.pt a = f.pt b → a = b

namespace RadicialOver

variable {f : X ⟶ Y} {D : Set Y}

lemma mono (h : f.RadicialOver D) {D' : Set Y} (le : D' ⊆ D) :
    f.RadicialOver D' :=
  fun K _ a b ha => h K a b (le ha)

lemma universallyInjective (h : f.RadicialOver Set.univ) :
    UniversallyInjective f := by
  apply ((tfae_universallyInjective f).out 1 2).mpr
  intro K _ a b e
  exact congrArg Scheme.pt.hom (h K ⟨a⟩ ⟨b⟩ trivial (Scheme.pt.ext e))

lemma precomp (h : f.RadicialOver D) (g : X' ⟶ X) [Mono g] :
    (g ≫ f).RadicialOver D := by
  intro K _ a b ha e
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp] at e
  exact Scheme.pt.ext ((cancel_mono g).mp (congrArg Scheme.pt.hom (h K _ _ ha e)))

lemma baseChange (h : f.RadicialOver D) {i : X' ⟶ X} {g : X' ⟶ Y'} {j : Y' ⟶ Y}
    (sq : IsPullback i g f j) :
    g.RadicialOver (j ⁻¹' D) := by
  intro K _ a b ha e
  refine Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom (h K (i.pt a) (i.pt b) ?_ ?_))
    (congrArg Scheme.pt.hom e))
  · rw [Scheme.pt.support_pt, ← comp_apply, sq.w]
    exact ha
  · rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, sq.w,
      Scheme.pt.pt_comp, Scheme.pt.pt_comp, e]

lemma subsingleton_fiber (h : f.RadicialOver D) {y : Y} (hy : y ∈ D) :
    Subsingleton (f.fiber y) := by
  let g := pullback.snd f (Y.fromSpecResidueField y)
  have : UniversallyInjective g := by
    refine ((h.baseChange (IsPullback.of_hasPullback f _)).mono ?_).universallyInjective
    intro z _
    rw [Set.mem_preimage, fromSpecResidueField_apply]
    exact hy
  exact ⟨fun _ _ => g.injective (Subsingleton.elim ..)⟩

lemma quasiFiniteAt (h : f.RadicialOver D) [LocallyOfFiniteType f]
    {x : X} (hx : f x ∈ D) :
    f.QuasiFiniteAt x := by
  have := h.subsingleton_fiber hx
  exact quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

end RadicialOver

variable (f : X ⟶ Y)

lemma surjective_mapRes_of_universallyInjective [UniversallyInjective f]
    (x : X) [CharZero (Y.residueField (f x))] :
    Function.Surjective (f.mapRes x) := by
  let := (f.mapRes x).toAlgebra
  have h := ((tfae_universallyInjective f).out 1 3).mp (inferInstance : UniversallyInjective f)
  have : IsPurelyInseparable (Y.residueField (f x)) (X.residueField x) := h.2 x
  exact IsPurelyInseparable.surjective_algebraMap_of_isSeparable
    (Y.residueField (f x)) (X.residueField x)

variable {K : Type u} [Field K]

lemma charZero_residueField (g : X ⟶ Sp K) [CharZero K] (x : X) :
    CharZero (X.residueField x) := by
  let φ := (g.pt (X.ptRes x)).toRingHom
  exact ⟨fun a b h => Nat.cast_injective (R := K) (φ.injective (by
    rw [map_natCast, map_natCast]; exact h))⟩

lemma finrank_field_of_universallyInjective (g : X ⟶ Sp K) [IsFinite g]
    [UniversallyInjective g] [CharZero K] (x : X) :
    (g.finrank (g x) : ℕ∞) = Module.length (X.Os x) (X.Os x) := by
  have : Subsingleton X := ⟨fun _ _ => g.injective (Subsingleton.elim ..)⟩
  let := Fintype.ofFinite X
  rw [finrank_field_of_rational, Fintype.sum_eq_single x _]
  · exact fun x' h => (h (Subsingleton.elim ..)).elim
  intro y
  have := charZero_residueField (𝟙 (Sp K)) (g y)
  obtain ⟨a,ha,e⟩ := Scheme.pt.exists_of_surjective_mapRes g
    (g.surjective_mapRes_of_universallyInjective y)
    (r := ⟨𝟙 _⟩) (Subsingleton.elim ..)
  exact ⟨a,ha,congrArg Scheme.pt.hom e⟩

open IsLocalRing in
lemma length_os_of_flat [Flat f] (x : X)
    (h : (maximalIdeal _).map (f.mapOs x) = maximalIdeal _) :
    Module.length (X.Os x) (X.Os x) = Module.length (Y.Os (f x)) (Y.Os (f x)) := by
  let := (f.mapOs x).toAlgebra
  have : IsLocalHom (algebraMap (Y.Os (f x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (f.mapOs x))
  have : Module.Flat (Y.Os (f x)) (X.Os x) := Flat.stalkMap f x
  rw [← (TensorProduct.AlgebraTensorModule.rid (Y.Os (f x)) _ _).length_eq,
      IsLocalRing.length_baseChange, RingHom.algebraMap_toAlgebra, h,
      (Module.length_eq_one_iff (R := X.Os x)).mpr _, mul_one]
  exact isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out

lemma length_os_of_flat_surjective [Flat f] [SurjectiveOnStalks f] (x : X) :
    Module.length (X.Os x) (X.Os x) = Module.length (Y.Os (f x)) (Y.Os (f x)) := by
  apply f.length_os_of_flat
  rw [← IsLocalRing.maximalIdeal_comap (f.mapOs x)]
  exact Ideal.map_comap_of_surjective _ (SurjectiveOnStalks.stalkMap_surjective f x) _

/-- Generic length formula in the radicial case. -/
lemma finrank_of_universallyInjective [IsFinite f] [Flat f] [UniversallyInjective f]
    (x : X) (h : IsField (Y.Os (f x))) [CharZero (Y.Os (f x))] :
    (f.finrank (f x) : ℕ∞) = Module.length (X.Os x) (X.Os x) := by
  let := h.toField
  let i : Sp (Y.Os (f x)) ⟶ Y := Y.fromSpecStalk (f x)
  have e : i (IsLocalRing.closedPoint _) = f x := pt.support_ptOs _
  obtain ⟨z,hz,hz'⟩ := Pullback.exists_preimage_pullback x _ e.symm
  have hBase : MorphismProperty.IsStableUnderBaseChange (@UniversallyInjective : MorphismProperty Scheme) :=
    UniversallyInjective.isStableUnderBaseChange
  have : UniversallyInjective (pullback.snd f i) :=
    hBase.of_isPullback (IsPullback.of_hasPullback f i) (inferInstance : UniversallyInjective f)
  have : Flat i := by
    apply Flat.of_stalkMap
    intro t
    have et : i t = f x := (congrArg i (Subsingleton.elim ..)).trans e
    have ht : IsField (Y.Os (i t)) := et.symm ▸ h
    let := ht.toField
    let := (i.mapOs t).toAlgebra
    exact inferInstanceAs (Module.Flat (Y.Os (i t)) ((Sp _).Os t))
  have : IsPreimmersion i :=
    inferInstanceAs (IsPreimmersion (Y.fromSpecStalk _))
  have h₁ := finrank_field_of_universallyInjective (pullback.snd f i) z
  rwa [finrank_pullback_snd, hz', e, length_os_of_flat_surjective (pullback.fst f i), hz] at h₁

variable [LocallyQuasiFinite f]

lemma coheight_le_of_locallyQuasiFinite (x : X) :
    Order.coheight x ≤ Order.coheight (f x) :=
  Order.coheight_le_coheight_apply_of_strictMono _ f.strictMono_of_locallyQuasiFinite _

lemma coheight_of_flat_locallyQuasiFinite [Flat f] (x : X) :
    Order.coheight (f x) = Order.coheight x := by
  symm
  refine Order.coheight_eq_of_strictMono _ f.strictMono_of_locallyQuasiFinite ?_ _
  intro a b h
  obtain ⟨a', ha', rfl⟩ := Flat.generalizingMap f h.le
  exact ⟨a', lt_of_le_not_ge (show a ≤ a' from ha') (fun h' =>
    h.not_ge (Specializes.map h' f.continuous)), rfl⟩

end AlgebraicGeometry.Scheme.Hom
