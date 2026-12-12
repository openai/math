module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Étale neighborhoods along p

`IsNeighborhood p f`: étale and an isomorphism modulo p. This is phrased
by asking for bijectivity of the map on field-valued points in characteristics
dividing p. This formulation does not need p prime; even p=0 is allowed,
in which case it just says f is an isomorphism.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {p : ℕ} {X Y Z S : Scheme.{0}}

/-- Étale, inducing an isomorphism mod p. -/
structure IsNeighborhood (p : ℕ) (f : X ⟶ Y) : Prop where
  etale : Etale f
  field : ∀ (K : Type) [Field K], (p : K) = 0 →
    Function.Bijective (f.pt : X.pt K → _)

namespace IsNeighborhood

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma comp (h : IsNeighborhood p f) (i : IsNeighborhood p g) :
    IsNeighborhood p (f ≫ g) where
  etale := by have := h.etale; have := i.etale; infer_instance
  field K _ hp := (i.field K hp).comp (h.field K hp)

lemma of_isIso (p : ℕ) (f : X ⟶ Y) [IsIso f] : IsNeighborhood p f where
  etale := by infer_instance
  field _ _ _ := f.pt_bijective

lemma of_comp (h : IsNeighborhood p (f ≫ g)) (i : IsNeighborhood p g) :
    IsNeighborhood p f where
  etale := by have := h.etale; have := i.etale; exact Etale.of_comp f g
  field K _ hp := by
    have h₁ : Function.Bijective (g.pt ∘ (f.pt : X.pt K → _)) := h.field K hp
    exact (Function.Bijective.of_comp_iff' (i.field K hp) _).mp h₁

lemma pullback {a : Z ⟶ X} {b : Z ⟶ S} {c : S ⟶ Y}
    (h : IsNeighborhood p f) (pb : IsPullback a b f c) :
    IsNeighborhood p b where
  etale := MorphismProperty.of_isPullback (P := @Etale) pb h.etale
  field K _ hp := by
    constructor
    · intro x y e
      refine pb.pt_ext ((h.field K hp).injective ?_) e
      rw [pb.pt_comm, pb.pt_comm, e]
    · intro y
      obtain ⟨x, e⟩ := (h.field K hp).surjective (c.pt y)
      exact ⟨_, pb.ptLift_snd x y e⟩

private lemma surjective_of_field
    (h : ∀ (K : Type) [Field K], Function.Surjective (f.pt : X.pt K → _)) :
    Surjective f := by
  refine ⟨fun y => ?_⟩
  obtain ⟨x, e⟩ := h (Y.residueField y) ⟨Y.fromSpecResidueField y⟩
  refine ⟨x.support, ?_⟩
  change (f.pt x).support = y
  rw [e]
  exact Scheme.fromSpecResidueField_apply y _

-- As in MixedTate.DA.GeomPoints, here using field points without field restriction.
lemma iso_of_etale_field [Etale f]
    (h : ∀ (K : Type) [Field K], Function.Bijective (f.pt : X.pt K → _)) :
    IsIso f := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨?_, surjective_of_field fun K _ => (h K).surjective⟩
  have : Mono f := by
    change MorphismProperty.monomorphisms _ f
    rw [← MorphismProperty.diagonal_isomorphisms]
    change IsIso (pullback.diagonal f)
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, surjective_of_field (fun K _ x => ?_)⟩
    let pb := IsPullback.of_hasPullback f f
    refine ⟨(pullback.fst f f).pt x, pb.pt_ext ?_ ?_⟩
    · rw [← Scheme.pt.pt_comp, pullback.diagonal_fst]
      rfl
    · rw [← Scheme.pt.pt_comp, pullback.diagonal_snd]
      apply (h K).injective
      exact pb.pt_comm _
  exact IsOpenImmersion.of_flat_of_mono f

lemma isIso (h : IsNeighborhood p f)
    (hp : ∀ (K : Type) [Field K], Y.pt K → (p : K) = 0) :
    IsIso f := by
  have := h.etale
  apply iso_of_etale_field
  intro K _
  exact ⟨fun {x _} e => (h.field K (hp K (f.pt x))).injective e,
    fun y => (h.field K (hp K y)).surjective y⟩

variable {R : Type} [CommRing R]

lemma isIso_over (h : IsNeighborhood p f) (π : Y ⟶ Sp R)
    (hp : IsNilpotent (p : R)) : IsIso f :=
  h.isIso fun _ _ y => by
    simpa using (hp.map (π.pt y).toRingHom).eq_zero

private lemma pt_fiber_bijective {a : Z ⟶ X} {b : Z ⟶ S} {c : S ⟶ Y}
    (pb : IsPullback a b f c) [IsIso b] (s : S.pt R) :
    ∃! x : X.pt R, f.pt x = c.pt s := by
  obtain ⟨z, rfl⟩ := b.pt_bijective.surjective s
  refine ⟨a.pt z, pb.pt_comm z, fun x hx => ?_⟩
  have hz := b.pt_bijective.injective (pb.ptLift_snd x _ hx)
  rw [← pb.ptLift_fst x _ hx, hz]

lemma pt_bijective (h : IsNeighborhood p f) (hp : IsNilpotent (p : R)) :
    Function.Bijective (f.pt : X.pt R → _) := by
  rw [Function.bijective_iff_existsUnique]
  intro y
  have pb := IsPullback.of_hasPullback f y.hom
  have := (h.pullback pb).isIso_over (𝟙 _) hp
  have hx := pt_fiber_bijective pb (show (Sp R).pt R from ⟨𝟙 _⟩)
  exact hx

/-- Detection after pullback detecting field points. -/
lemma of_iso_pullback [Etale f] {a : Z ⟶ X} {b : Z ⟶ S} {c : S ⟶ Y}
    (pb : IsPullback a b f c) [IsIso b]
    (hc : ∀ (K : Type) [Field K], (p : K) = 0 → Function.Surjective (c.pt : S.pt K → _)) :
    IsNeighborhood p f where
  etale := inferInstance
  field K _ hp := by
    rw [Function.bijective_iff_existsUnique]
    intro y
    obtain ⟨s, rfl⟩ := hc K hp y
    exact pt_fiber_bijective pb s

variable {A B : SchFT R} {u : A ⟶ B} {R' : Type} [CommRing R'] {σ : R →+* R'}
  {A' B' : SchFT R'} {v : A' ⟶ B'}
  {a : SFT.Cart (Sp.map σ) A' A} {b : SFT.Cart (Sp.map σ) B' B}

lemma cart (h : IsNeighborhood p u.hom) (e : a.Comm b v u) :
    IsNeighborhood p v.hom :=
  h.pullback e.pb

lemma baseChange (h : IsNeighborhood p u.hom) (σ : R →+* R') :
    IsNeighborhood p (u.baseChange (Sp.map σ)).hom :=
  h.cart (SFT.comm_baseChange ..)

lemma isIso_cart (h : IsNeighborhood p u.hom) (e : a.Comm b v u)
    (hp : IsNilpotent (p : R')) : IsIso v := by
  have : IsIso ((SFT.forget _).map v) := (h.cart e).isIso_over B'.π hp
  exact isIso_of_reflects_iso v (SFT.forget _)

lemma isIso_baseChange (h : IsNeighborhood p u.hom) (σ : R →+* R')
    (hp : IsNilpotent (p : R')) : IsIso (u.baseChange (Sp.map σ)) :=
  h.isIso_cart (SFT.comm_baseChange ..) hp

lemma of_isIso_cart [Etale u.hom] (e : a.Comm b v u) [IsIso v]
    (surj : Function.Surjective σ)
    (ker : RingHom.ker σ ≤ (Ideal.span {(p : R)}).radical) :
    IsNeighborhood p u.hom := by
  apply of_iso_pullback e.pb
  intro K _ hp y
  let j := (B.π.pt y).toRingHom
  have k : RingHom.ker σ ≤ RingHom.ker j := by
    have sp : Ideal.span {(p : R)} ≤ RingHom.ker j := by
      simp [Ideal.span_le, hp]
    refine le_trans ker (le_trans (Ideal.radical_mono sp) ?_)
    intro x hx
    obtain ⟨n, hn⟩ := hx
    rw [RingHom.mem_ker, map_pow] at hn
    exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n, hn⟩)
  let ρ := RingHom.liftOfSurjective σ surj ⟨j, k⟩
  have eq : B.π.pt y = (Sp.map σ).pt (Sp.pt ρ) := by
    have eq : ρ.comp σ = j :=
      congrArg Subtype.val ((RingHom.liftOfSurjective σ surj).symm_apply_apply ⟨j, k⟩)
    rw [Sp.map_pt, Sp.toRingHom_pt, eq]
    exact (Sp.pt_toRingHom _).symm
  exact ⟨_, b.pb.ptLift_fst _ _ eq⟩

lemma of_isIso_baseChange [Etale u.hom] (σ : R →+* R')
    [IsIso (u.baseChange (Sp.map σ))]
    (surj : Function.Surjective σ)
    (ker : RingHom.ker σ ≤ (Ideal.span {(p : R)}).radical) :
    IsNeighborhood p u.hom :=
  of_isIso_cart (SFT.comm_baseChange ..) surj ker

lemma iff_mod (u : A ⟶ B) :
    IsNeighborhood p u.hom ↔ Etale u.hom ∧
      IsIso (u.baseChange (Sp.map (Ideal.Quotient.mk (Ideal.span {(p : R)})))) := by
  constructor
  · intro h
    refine ⟨h.etale, h.isIso_baseChange _ ⟨1, ?_⟩⟩
    rw [pow_one, ← map_natCast (Ideal.Quotient.mk _) p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  · rintro ⟨het, hi⟩
    exact of_isIso_baseChange (Ideal.Quotient.mk (Ideal.span {(p : R)}))
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact Ideal.le_radical)

def property (p : ℕ) : MorphismProperty Scheme.{0} :=
  fun _ _ f => IsNeighborhood p f

instance : (property p).IsMultiplicative where
  id_mem X := of_isIso p (𝟙 X)
  comp_mem _ _ := comp

instance : (property p).IsStableUnderBaseChange where
  of_isPullback pb h := pullback h pb

end IsNeighborhood
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces
