module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

/-! # Cohomology relative to a subset
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

variable {X Y Z D E : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace D] [TopologicalSpace E] (R : Type) [Ring R] {i j : ℤ}
  {s : Set X} {t : Set Y} {u : Set Z}

/-- Subtype inclusion. -/
@[simps!] def subVal (s : Set X) : C(s, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction to subsets. -/
@[simps!] def subMap (f : C(X, Y)) (h : MapsTo f s t) : C(s, t) :=
  ⟨fun x => ⟨f x.1, h x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Singular cohomology relative to a subset. -/
abbrev subH (s : Set X) (i : ℤ) := relCohom R (subVal s) i

/-- Pullback on relative cohomology. -/
def subPull (f : C(X, Y)) (h : MapsTo f s t) (i : ℤ) : subH R t i →ₗ[R] subH R s i :=
  relPullH R _ _ f (subMap f h) rfl i

lemma subPull_def (f : C(X, Y)) (h : MapsTo f s t) (i : ℤ) :
    subPull R f h i = relPullH R (subVal s) (subVal t) f (subMap f h) rfl i := rfl

@[simp] lemma subPull_id (s : Set X) (i : ℤ) :
    subPull R (.id X) (mapsTo_id s) i = LinearMap.id :=
  relPullH_id R (subVal s) i

lemma subPull_comp (f : C(X, Y)) (h : MapsTo f s t)
    (g : C(Y, Z)) (k : MapsTo g t u) (i : ℤ) :
    subPull R f h i ∘ₗ subPull R g k i = subPull R (g.comp f) (k.comp h) i :=
  relPullH_comp R (subVal s) (subVal t) f (subMap f h) rfl
    (subVal u) g (subMap g k) rfl i

lemma subPull_comp_apply (f : C(X, Y)) (h : MapsTo f s t)
    (g : C(Y, Z)) (k : MapsTo g t u) (x : subH R u i) :
    subPull R f h i (subPull R g k i x) = subPull R (g.comp f) (k.comp h) i x :=
  DFunLike.congr_fun (subPull_comp R f h g k i) x

lemma subPull_bijective (f : C(X, Y)) (h : MapsTo f s t)
    (hf : ∀ i, Function.Bijective (pullH R f i))
    (hg : ∀ i, Function.Bijective (pullH R (subMap f h) i)) (i : ℤ) :
    Function.Bijective (subPull R f h i) :=
  relPullH_bijective R _ _ _ _ _ hf hg i

variable {s' s'' : Set X} {t' : Set Y}

/-- Forgetful map along an inclusion. -/
def subForget (h : s ⊆ s') (i : ℤ) : subH R s' i →ₗ[R] subH R s i :=
  subPull R (.id X) h i

@[simp] lemma subForget_id (s : Set X) (i : ℤ) : subForget R (subset_refl s) i = LinearMap.id :=
  subPull_id R s i

lemma subForget_subPull (h : s ⊆ s') (f : C(X, Y)) (k : MapsTo f s' t)
    (x : subH R t i) :
    subForget R h i (subPull R f k i x) = subPull R f (k.mono_left h) i x :=
  subPull_comp_apply R (.id _) h f k x

lemma subPull_subForget (f : C(X, Y)) (k : MapsTo f s t) (h : t ⊆ t')
    (x : subH R t' i) :
    subPull R f k i (subForget R h i x) = subPull R f (k.mono_right h) i x :=
  subPull_comp_apply R f k (.id _) h x

lemma subForget_subForget (h : s ⊆ s') (k : s' ⊆ s'') (x : subH R s'' i) :
    subForget R h i (subForget R k i x) = subForget R (h.trans k) i x :=
  subPull_comp_apply R (.id _) h (.id _) k x

section Compare

variable (d : C(D, X)) (s : Set X) (hd : IsEmbedding d) (hr : range d = s)

def subRep (hr : range d = s) : C(D, s) :=
  ⟨fun x => ⟨d x, hr ▸ mem_range_self x⟩, d.continuous.subtype_mk _⟩

include hd in
lemma isHomeomorph_subRep : IsHomeomorph (subRep d s hr) := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp hd, fun x => ?_⟩
  obtain ⟨y,hy⟩ := (Set.ext_iff.mp hr _).mpr x.2
  exact ⟨y, Subtype.ext hy⟩

/-- Comparison with the relative cohomology of a map embedding onto the subset. -/
def subEquiv (hd : IsEmbedding d) (hr : range d = s) (i : ℤ) :
    subH R s i ≃ₗ[R] relCohom R d i :=
  LinearEquiv.ofBijective _ (relPullH_bijective R d (subVal s)
    (.id _) (subRep d s hr) rfl (by simp [Function.bijective_id])
    (pullH_bijective R _ (isHomeomorph_subRep d s hd hr)) i)

lemma subEquiv_apply (x : subH R s i) :
    subEquiv R d s hd hr i x = relPullH R _ (subVal s) (.id _) (subRep d s hr) rfl i x := rfl

variable (e : C(E, Y)) (t : Set Y) (he : IsEmbedding e) (het : range e = t)
  (f : C(X, Y)) (g : C(D, E)) (w : f.comp d = e.comp g) (h : MapsTo f s t)

lemma subEquiv_subPull (x : subH R t i) :
    subEquiv R d s hd hr i (subPull R f h i x) =
      relPullH R d e f g w i (subEquiv R e t he het i x) := by
  have hg : (subMap f h).comp (subRep d s hr) = (subRep e t het).comp g :=
    ContinuousMap.ext fun y => Subtype.ext (DFunLike.congr_fun w y)
  erw [subEquiv_apply R d s hd hr (subPull R f h i x), subPull_def, subEquiv_apply R e t he het x,
    relPullH_comp_apply, relPullH_comp_apply]
  simp only [hg, ContinuousMap.comp_id, ContinuousMap.id_comp]

lemma subEquiv_symm_relPullH (x : relCohom R e i) :
    (subEquiv R d s hd hr i).symm (relPullH R d e f g w i x) =
      subPull R f h i ((subEquiv R e t he het i).symm x) := by
  obtain ⟨x,rfl⟩ := (subEquiv R e t he het i).surjective x
  rw [LinearEquiv.symm_apply_apply, ← subEquiv_subPull R d s hd hr e t he het f g w h,
    LinearEquiv.symm_apply_apply]

end Compare

end OAI.NumberTheory.Transcendence.Betti
