module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgScheme
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Projective equivalences of complete intersections
-/

public section
open AlgebraicGeometry CategoryTheory
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

variable {P : Format} {R A : Type} [CommRing R] [CommRing A]
variable {f f' f'' : Eqns P R} {g g' : GL P.J R}

lemma Lift.refl (f : Eqns P R) : f.Lift f 1 :=
  ⟨.refl _, by simp⟩

lemma Lift.trans (h : f.Lift f' g) (h' : f'.Lift f'' g') :
    f.Lift f'' (g' * g) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e ≪≫ e', ?_⟩
  rw [PSpace.relGL_mul, ← Category.assoc, he, Category.assoc, he',
    ← Category.assoc]; rfl

lemma Lift.symm (h : f.Lift f' g) : f'.Lift f g⁻¹ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi e.hom, Iso.symm_hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← he,
    Category.assoc, PSpace.relGL_comp_inv, Category.comp_id]

lemma Lift.map (h : f.Lift f' g) (a : R →+* A) :
    (f.map a).Lift (f'.map a) (Matrix.GeneralLinearGroup.map a g) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(f.cart a rfl).liftIso (f'.cart a rfl) e, ?_⟩
  apply ((f.comm_cart a rfl).comp (PSpace.relCart_comm_relGL g a)).unique
  rw [he]
  exact ((f.cart a rfl).comm_liftMap _ _).comp (f'.comm_cart a rfl)

lemma Lift.projEquiv (h : f.Lift f' g) : f.ProjEquiv f' := ⟨_, h⟩

@[refl] lemma ProjEquiv.refl (f : Eqns P R) : f.ProjEquiv f :=
  (Lift.refl f).projEquiv

@[symm] lemma ProjEquiv.symm (h : f.ProjEquiv f') : f'.ProjEquiv f :=
  have ⟨_, e⟩ := h; e.symm.projEquiv

lemma ProjEquiv.trans (h : f.ProjEquiv f') (h' : f'.ProjEquiv f'') : f.ProjEquiv f'' :=
  have ⟨_, e⟩ := h
  have ⟨_, e'⟩ := h'
  (e.trans e').projEquiv

lemma ProjEquiv.map (h : f.ProjEquiv f') (a : R →+* A) : (f.map a).ProjEquiv (f'.map a) :=
  have ⟨_, e⟩ := h; (e.map a).projEquiv

lemma equivalence_projEquiv :
    Equivalence (ProjEquiv : Eqns P R → _ → Prop) :=
  ⟨ProjEquiv.refl, ProjEquiv.symm, ProjEquiv.trans⟩

lemma Good.of_cart (hf : f.Good) {g : Eqns P A} {u : Sp A ⟶ Sp R}
    (c : SFT.Cart u g.scheme f.scheme) : g.Good := by
  have := hf.smooth
  exact ⟨MorphismProperty.of_isPullback c.pb hf.smooth,
    fun x => (Scheme.Hom.rdim_baseChange c.pb x).trans (hf.rdim _)⟩

lemma Good.map (hf : f.Good) (a : R →+* A) : (f.map a).Good :=
  hf.of_cart (f.cart a rfl)

lemma Lift.good_iff (h : f.Lift f' g) : f.Good ↔ f'.Good :=
  have ⟨e, _⟩ := h
  ⟨fun hf => hf.of_cart (.ofIso e.symm), fun hf => hf.of_cart (.ofIso e)⟩

lemma ProjEquiv.good_iff (h : f.ProjEquiv f') : f.Good ↔ f'.Good :=
  have ⟨_, e⟩ := h
  e.good_iff

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
