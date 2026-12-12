module

public import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionSpan
import OAI.NumberTheory.Transcendence.Geo.Point.ClosedRep

/-! # Using the suspension span to transfer a property
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open Betti PairVertex SFT Set Topology

/-- Change subset-relative cohomology to the actual pairs in a span. -/
private lemma relSpan {X Y T U S Z R : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace Z] [TopologicalSpace R]
    (F : Type) [Field F]
    (i : C(Y, X)) (i' : C(U, T)) (j : C(Z, S)) (b : C(R, S))
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hj : IsEmbedding j) (hb : IsEmbedding b)
    (p : C(T, X)) (p' : C(U, Y)) (ep : p.comp i' = i.comp p')
    (k : C(T, S)) (k' : C(U, Z)) (ek : k.comp i' = j.comp k')
    (c : C(R, Z)) (ec : b = j.comp c)
    {A : Set X} {A' : Set T} {C₁ C₂ : Set S}
    (ri : range i = A) (ri' : range i' = A') (rj : range j = C₁) (rb : range b = C₂)
    (n : ℤ) (mp : MapsTo p A' A) (mk : MapsTo k A' C₁) (mc : C₂ ⊆ C₁)
    (h : GoodSpan (subPull F p mp n) (subPull F k mk n) (subForget F mc n)) :
    GoodSpan (relPullH F i' i p p' ep n) (relPullH F i' j k k' ek n)
      (relPullH F b j (.id _) c ec n) :=
  h.transfer (subEquiv F i _ hi ri n) (subEquiv F i' _ hi' ri' n)
    (subEquiv F j _ hj rj n) (subEquiv F b _ hb rb n)
    (subEquiv_subPull F i' _ hi' ri' i _ hi ri _ _ ep mp)
    (subEquiv_subPull F i' _ hi' ri' j _ hj rj _ _ ek mk)
    (subEquiv_subPull F b _ hb rb j _ hj rj (.id _) _ ec mc)
    (LinearEquiv.surjective _) (LinearEquiv.surjective _)
    (fun _ => (LinearEquiv.map_eq_zero_iff _).mp)

private lemma propagateSpan {K : Type} [Field K] {s : K →+* ℂ} {F : Type} [Field F]
    {st : Stabilization s F} {P : PairVertex K → Prop} (hp : Propagates st P)
    {V Z W : PairVertex K} {g h}
    (hg : Arrow st Z V.stab g) (hh : Arrow st Z W h)
    (good : GoodSpan (V.fstPull s F) g h) (pw : P W) : P V := by
  apply hp (.stabilize V) hg hh _ _ pw
  · intro x
    obtain ⟨y,hy⟩ := good.1 (st.map V x)
    exact ⟨y,hy.symm⟩
  · intro x y he hy
    obtain ⟨a,ha⟩ := good.2 y hy
    exact st.independent V x a (he.trans ha)

theorem SuspensionTransfer.assemblyStep : SuspensionSpan → SuspensionTransfer := by
  intro span K _ _ s F _ st P hp D X Y d _ S B i _ n t hb hy endstep
  let Z := Limits.pullback S.q i
  let j : Z ⟶ S.space := Limits.pullback.fst _ _
  have pj : IsPullback j _ S.q i := IsPullback.of_hasPullback S.q i
  have cj : IsClosedImmersion j.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_hom pj).flip ‹_›
  have rj := range_hom_of_isPullback pj
  have bi : B ⊆ range i.hom := by rw [hy]; exact subset_union_right
  obtain ⟨R,c,cb,rb⟩ := exists_closedRep_inside j (hb.preimage S.q.hom.continuous)
    (by rw [rj]; exact preimage_mono bi)
  let i' := prodMap i (𝟙 (Gm K))
  have ri' : range i'.hom = (fst _ _).hom ⁻¹' range i.hom :=
    range_hom_of_isPullback (isPullback_of_hom (isPullback_prodMap_id i (Gm K)))
  obtain ⟨k',ek⟩ : ∃ k', i' ≫ S.k = k' ≫ j := by
    have sq : (i' ≫ S.k) ≫ S.q = fst _ _ ≫ i := by
      rw [Category.assoc, S.k_q, prodMap_fst]
    exact ⟨_, (pj.lift_fst _ _ sq).symm⟩
  refine propagateSpan hp
    (.pull j i' S.k k' ek _ _)
    (.pull j (c ≫ j) (𝟙 _) c (Category.comp_id _) _ _) ?_
    (endstep _ rb)
  let z := Sp.pt s
  exact relSpan F (i.an z) (i'.an z) (j.an z) ((c ≫ j).an z)
    (i.isEmbedding_an z) (i'.isEmbedding_an z)
    (j.isEmbedding_an z) ((c ≫ j).isEmbedding_an z)
    _ _ (an_comm z (prodMap_fst _ _)) _ _ (an_comm z ek) _ (comp_an c j z)
    (i.range_an z) (i'.range_an_eq z ri') (j.range_an_eq z rj) ((c ≫ j).range_an_eq z rb)
    (n+1) (mapsTo_preimage ((fst X (Gm K)).an z) (X.anSet z (range i.hom)))
    (S.mapsTo z (X.anSet z (range i.hom))) (anSet_mono z (preimage_mono bi))
    (span z F d S bi hb hy (n+1))

end OAI.NumberTheory.Transcendence.TopAffine
