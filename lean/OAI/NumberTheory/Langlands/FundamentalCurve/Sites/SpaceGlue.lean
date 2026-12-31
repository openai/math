module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Space descent: gluing continuous maps along basic covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory PrimeSpectrum

variable {k : Type} [CommRing k]


open scoped TensorProduct in
private theorem amalgamate {K L M : Type} [Field K] [Field L] [Field M]
    (f : K →+* L) (g : K →+* M) :
    ∃ (T : CommRingCat.{0}) (l : L →+* T) (m : M →+* T),
      Nonempty (PrimeSpectrum T) ∧ ∀ x, l (f x) = m (g x) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let l : L →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeLeft
  let m : M →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeRight
  have : Nonempty (PrimeSpectrum (L ⊗[K] M)) := inferInstance
  exact ⟨.of (L ⊗[K] M), l.toRingHom, m.toRingHom, this,
    fun x => (l.commutes x).trans (m.commutes x).symm⟩

private theorem square_point {X Y Z P : CommRingCat.{0}} {p : X ⟶ P} {q : Y ⟶ P}
    {f : Z ⟶ X} {g : Z ⟶ Y} (sq : IsPushout f g p q)
    {x : PrimeSpectrum X} {y : PrimeSpectrum Y} (h : comap f.hom x = comap g.hom y) :
    ∃ a, comap p.hom a = x ∧ comap q.hom a = y := by
  let I := (comap f.hom x).asIdeal
  have hg : I = Ideal.comap g.hom y.asIdeal := congrArg PrimeSpectrum.asIdeal h
  obtain ⟨T, l, m, ⟨t⟩, e⟩ := amalgamate
    (Ideal.ResidueField.map I x.asIdeal f.hom rfl)
    (Ideal.ResidueField.map I y.asIdeal g.hom hg)
  obtain ⟨d, hd, hd'⟩ := sq.exists_desc (W := T)
    (CommRingCat.ofHom (l.comp (algebraMap X _)))
    (CommRingCat.ofHom (m.comp (algebraMap Y _))) (by
      ext z
      specialize e (algebraMap Z I.ResidueField z)
      erw [Ideal.ResidueField.map_algebraMap, Ideal.ResidueField.map_algebraMap] at e
      exact e)
  refine ⟨comap d.hom t, ?_, ?_⟩
  · rw [← comap_comp_apply, ← CommRingCat.hom_comp, hd, CommRingCat.hom_ofHom, comap_comp_apply]
    exact (residueField_comap x).le ⟨_, rfl⟩
  · rw [← comap_comp_apply, ← CommRingCat.hom_comp, hd', CommRingCat.hom_ofHom, comap_comp_apply]
    exact (residueField_comap y).le ⟨_, rfl⟩

variable {P X Y Z : Aff k}

theorem space_square {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback p q f g) {x : X.space} {y : Y.space} (h : spaceMap f x = spaceMap g y) :
    ∃ a, spaceMap p a = x ∧ spaceMap q a = y :=
  square_point (isPullback_iff_ring.mp sq) h

theorem IsPrincipal.space_open {f : X ⟶ Y} {a : Y.unop} (hf : IsPrincipal f a) :
    IsOpenMap (spaceMap f) := by
  let := affAlg f
  have : Module.Flat Y.unop X.unop := hf.flat
  have : IsLocalization.Away a X.unop := hf
  have : Algebra.FinitePresentation Y.unop X.unop := IsLocalization.Away.finitePresentation a
  exact isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := Y.unop) (S := X.unop)

theorem PositiveFree.space_open {f : X ⟶ Y} (hf : PositiveFree f) :
    IsOpenMap (spaceMap f) := by
  let := affAlg f
  obtain ⟨_, ⟨b⟩⟩ := hf
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  have := Module.finitePresentation_of_projective Y.unop X.unop
  exact isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := Y.unop) (S := X.unop)

variable {ι : Type*} {U : ι → Aff k} {f : ∀ i, U i ⟶ X}

theorem AffBasic.space_open (hf : AffBasic f) (i) : IsOpenMap (spaceMap (f i)) := by
  rcases hf with ⟨_, _, h⟩ | ⟨_, h⟩ <;> exact (h i).space_open

theorem AffBasic.isOpen_of_preimage (hf : AffBasic f) (s : Set X.space)
    (h : ∀ i, IsOpen (spaceMap (f i) ⁻¹' s)) : IsOpen s := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨i, y, rfl⟩ := hf.joint x
  exact ⟨_, Set.image_preimage_subset _ _, hf.space_open i _ (h i), y, hx, rfl⟩

variable {M : Type*} [TopologicalSpace M]

theorem AffBasic.glue_space (hf : AffBasic f) (s : ∀ i, C((U i).space, M))
    (h : ∀ i j x y, spaceMap (f i) x = spaceMap (f j) y → s i x = s j y) :
    ∃! t : C(X.space, M), ∀ i x, t (spaceMap (f i) x) = s i x := by
  choose i y hy using hf.joint
  let t : X.space → M := fun x => s (i x) (y x)
  have ht j x : t (spaceMap (f j) x) = s j x := h _ _ _ _ (hy _)
  refine ⟨⟨t, ?_⟩, ht, fun t' ht' => ContinuousMap.ext fun x => ?_⟩
  · refine continuous_def.mpr fun u hu => hf.isOpen_of_preimage _ fun j => ?_
    simpa only [Set.preimage_preimage, ht] using hu.preimage (s j).continuous
  · exact (congrArg t' (hy x)).symm.trans (ht' _ _)

theorem BasicCover.glue_space {D : Display k} [IsSite D] {X : D.Test} (c : BasicCover X)
    (s : ∀ i, C((c.Y i).base.space, M))
    (h : ∀ i j (Z : D.Test) (p : Z ⟶ c.Y i) (q : Z ⟶ c.Y j), p ≫ c.f i = q ≫ c.f j →
      ∀ z, s i (spaceMap (baseMap p) z) = s j (spaceMap (baseMap q) z)) :
    ∃! t : C(X.base.space, M), ∀ i x, t (spaceMap (baseMap (c.f i)) x) = s i x := by
  apply c.basic.glue_space
  intro i j x y e
  obtain ⟨Z, p, q, -, sq, sq'⟩ := (c.vflat j).exists_square (c.f i)
  obtain ⟨z, rfl, rfl⟩ := space_square sq' e
  exact h i j _ p q sq.w z

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
