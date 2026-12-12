module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Graph

/-!
# Contracting one side of the common modification

Glue along the collar and check properness. This gives the union
lemma for compactifications.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

variable {U V W P S : Scheme.{0}}

structure Union (i : W ⟶ U) (j : W ⟶ V) (a : U ⟶ X) (b : V ⟶ X) : Prop where
  pb : IsPullback i j a b
  cov : ∀ x : X, x ∈ Set.range a ∨ x ∈ Set.range b

open WalkingSpan in
lemma glue (i : W ⟶ U) (j : W ⟶ V) [IsOpenImmersion i] [IsOpenImmersion j] :
    ∃ (X : Scheme) (a : U ⟶ X) (b : V ⟶ X),
      IsOpenImmersion a ∧ IsOpenImmersion b ∧ Union i j a b := by
  let F := span i j
  have {x y} (f : x ⟶ y) : IsOpenImmersion (F.map f) := by
    cases f with
    | id => change IsOpenImmersion (F.map (𝟙 x)); rw [F.map_id]; infer_instance
    | init p =>
      cases p
      · exact inferInstanceAs (IsOpenImmersion i)
      · exact inferInstanceAs (IsOpenImmersion j)
  let a : U ⟶ _ := colimit.ι F left
  let b : V ⟶ _ := colimit.ι F right
  have ea : i ≫ a = colimit.ι F zero := colimit.w F WalkingSpan.Hom.fst
  have eb : j ≫ b = colimit.ι F zero := colimit.w F WalkingSpan.Hom.snd
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (colimit.ι F left))
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (colimit.ι F right))
  have e := eb.trans ea.symm
  refine ⟨_,a,b,inferInstance,inferInstance, IsOpenImmersion.isPullback i j a b e
    (le_antisymm ?_ (into e)), ?_⟩
  · rintro y ⟨x,h⟩
    obtain ⟨k,f,g,z,-,ez⟩ := (IsLocallyDirected.ι_eq_ι_iff F (i := left) (j := right)).mp h
    cases f <;> cases g
    exact ⟨z,ez⟩
  · intro x
    obtain ⟨(_ | (_ | _)),y,rfl⟩ := IsLocallyDirected.ι_jointly_surjective F x
    · exact .inl ⟨i y,by rw [← Hom.comp_apply,ea]⟩
    · exact .inl ⟨y,rfl⟩
    · exact .inr ⟨y,rfl⟩

namespace Union

variable {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}

lemma flip (h : Union i j a b) : Union j i b a := ⟨h.pb.flip,fun x => (h.cov x).symm⟩

lemma compat (h : Union i j a b) {u : U ⟶ S} {v : V ⟶ S} (e : i ≫ u = j ≫ v) :
    pullback.fst a b ≫ u = pullback.snd a b ≫ v := by
  obtain ⟨l,e₁,e₂⟩ := h.pb.exists_lift _ _ pullback.condition
  rw [← e₁, ← e₂, Category.assoc, e, Category.assoc]

variable [IsOpenImmersion a] [IsOpenImmersion b]

abbrev cover (h : Union i j a b) : X.OpenCover :=
  Cover.mkOfCovers Bool (Bool.rec U V) (Bool.rec a b)
    (by exact fun x => (h.cov x).elim (fun r => ⟨false,r⟩) (fun r => ⟨true,r⟩))
    (by exact Bool.rec (inferInstanceAs (IsOpenImmersion a)) (inferInstanceAs (IsOpenImmersion b)))

lemma ext (h : Union i j a b) {f g : X ⟶ Y} (l : a ≫ f = a ≫ g) (r : b ≫ f = b ≫ g) : f = g :=
  h.cover.hom_ext f g (Bool.rec l r)

lemma desc (h : Union i j a b) {u : U ⟶ S} {v : V ⟶ S} (e : i ≫ u = j ≫ v) :
    ∃ π : X ⟶ S, a ≫ π = u ∧ b ≫ π = v := by
  let d : ∀ x, h.cover.X x ⟶ S := Bool.rec u v
  have r (x y) : pullback.fst (h.cover.f x) (h.cover.f y) ≫ d x =
      pullback.snd (h.cover.f x) (h.cover.f y) ≫ d y := by
    have same (z) : pullback.fst (h.cover.f z) (h.cover.f z) = pullback.snd _ _ :=
      (cancel_mono (h.cover.f z)).mp pullback.condition
    cases x <;> cases y
    · exact congrArg (· ≫ d false) (same false)
    · exact h.compat e
    · exact h.flip.compat e.symm
    · exact congrArg (· ≫ d true) (same true)
  exact ⟨_,h.cover.ι_glueMorphisms d r false,h.cover.ι_glueMorphisms d r true⟩

lemma lft (h : Union i j a b) (f : X ⟶ S)
    (l : LocallyOfFiniteType (a ≫ f)) (r : LocallyOfFiniteType (b ≫ f)) :
    LocallyOfFiniteType f := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  exact (IsZariskiLocalAtSource.iff_of_openCover h.cover).mpr (Bool.rec l r)

variable [IsOpenImmersion i] [IsOpenImmersion j] (h : Union i j a b)
  (f : X ⟶ Y) [IsOpenImmersion (a ≫ f)] [IsOpenImmersion (b ≫ f)]
  (sq : IsPullback i j (a ≫ f) (b ≫ f))
include h sq

omit [IsOpenImmersion b] [IsOpenImmersion (b ≫ f)] [IsOpenImmersion i] in
lemma chart : OpenOver f (a ≫ f).opensRange := by
  refine openOver_chart f _ a ?_ inferInstance
  intro x hx
  rcases h.cov x with hx | ⟨v,rfl⟩
  · exact hx
  exact (range_pb h.pb).ge ((range_pb sq).le hx)

lemma openImm : IsOpenImmersion f := by
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage
  intro x
  rcases h.cov x with ⟨u,rfl⟩ | ⟨v,rfl⟩
  · exact ⟨(a ≫ f).opensRange,⟨u,rfl⟩,h.chart f sq⟩
  · exact ⟨(b ≫ f).opensRange,⟨v,rfl⟩,h.flip.chart f sq.flip⟩

end Union

lemma closed_local (f : X ⟶ Y) [Mono f] (L : Y.Opens)
    (h : ∀ {T Z : Scheme} (r : T ⟶ Z) [IsSchemeTheoreticallyDominant r]
      (x : T ⟶ X) (y : Z ⟶ Y), r ≫ y = x ≫ f → (∀ z, y z ∈ L) →
        ∃ i : Z ⟶ X, i ≫ f = y) :
    IsClosedImmersion (f ∣_ L) := by
  let g := f ∣_ L
  obtain ⟨i,ei⟩ := h g.toImage (f ⁻¹ᵁ L).ι (g.imageι ≫ L.ι)
    (by rw [Hom.toImage_imageι_assoc]; exact morphismRestrict_ι f L)
    (fun z => (g.imageι z).2)
  obtain ⟨j,l,m⟩ := (isPullback_morphismRestrict f L).exists_lift _ _ ei.symm
  have : IsIso g.toImage := ⟨j,
    by rw [← cancel_mono (f ⁻¹ᵁ L).ι, Category.assoc,m, Category.id_comp,
      ← cancel_mono f, Category.assoc, ei, Hom.toImage_imageι_assoc]; exact morphismRestrict_ι f L,
    by rw [← cancel_mono g.imageι, Category.assoc, Hom.toImage_imageι, Category.id_comp]; exact l⟩
  change IsClosedImmersion g; rw [← g.toImage_imageι]; infer_instance

lemma diag_local (f : X ⟶ S) {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}
    [IsOpenImmersion a] [IsOpenImmersion b] (sq : IsPullback i j a b) (g : Graph i j)
    {x : (pullback f f : Scheme)} (l : pullback.fst f f x ∈ Set.range a) (r : pullback.snd f f x ∈ Set.range b) :
    ∃ L, x ∈ L ∧ IsClosedImmersion ((pullback.diagonal f) ∣_ L) := by
  refine ⟨pullback.fst f f ⁻¹ᵁ a.opensRange ⊓ pullback.snd f f ⁻¹ᵁ b.opensRange,
    ⟨l,r⟩, closed_local _ _ ?_⟩
  intro T Z d _ t y e hy
  obtain ⟨u,eu⟩ := factor (y ≫ pullback.fst ..) a (fun z => (hy z).1)
  obtain ⟨v,ev⟩ := factor (y ≫ pullback.snd ..) b (fun z => (hy z).2)
  obtain ⟨w,l,r⟩ := sq.exists_lift (d ≫ u) (d ≫ v) (by
    rw [Category.assoc, Category.assoc, eu, ev, ← Category.assoc, ← Category.assoc d y, e]; simp)
  obtain ⟨k,rfl,rfl⟩ := g d w u v l.symm r.symm
  refine ⟨(k ≫ i) ≫ a, pullback.hom_ext (by simpa using eu) ?_⟩
  simpa [sq.w] using ev

lemma Union.sep [U.IsSeparated] [V.IsSeparated] {i : W ⟶ U} {j : W ⟶ V}
    {a : U ⟶ X} {b : V ⟶ X} [IsOpenImmersion a] [IsOpenImmersion b]
    (h : Union i j a b) (g : Graph i j) (f : X ⟶ S) : IsSeparated f := by
  constructor
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  have self {T} (a : T ⟶ X) [Mono a] : IsPullback (𝟙 T) (𝟙 T) a a :=
    .of_horiz_isIso_mono ⟨rfl⟩
  intro x
  rcases h.cov (pullback.fst f f x) with l|l <;> rcases h.cov (pullback.snd f f x) with r|r
  · exact diag_local f (self a) (Graph.proper (𝟙 _) (𝟙 _)) l r
  · exact diag_local f h.pb g l r
  · exact diag_local f h.pb.flip (Graph.flip g) l r
  · exact diag_local f (self b) (Graph.proper (𝟙 _) (𝟙 _)) l r

lemma uc (f : X ⟶ S) (a : U ⟶ X) (b : V ⟶ X)
    (ha : IsProper (a ≫ f)) (hb : IsProper (b ≫ f))
    (cov : ∀ x, x ∈ Set.range a ∨ x ∈ Set.range b) :
    UniversallyClosed f := by
  constructor
  intro Z T i j g sq C hC
  have part {W} (w : W ⟶ X) (hw : IsProper (w ≫ f)) :
      IsClosed (g '' (C ∩ i ⁻¹' Set.range w)) := by
    have : IsProper (pullback.fst i w ≫ g) := MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback i w).paste_horiz sq).flip hw
    rw [← Scheme.Pullback.range_fst, ← Set.image_preimage_eq_inter_range, ← Set.image_comp]
    exact (pullback.fst i w ≫ g).isClosedMap _ (hC.preimage (pullback.fst i w).continuous)
  have e : C ∩ i ⁻¹' Set.range a ∪ (C ∩ i ⁻¹' Set.range b) = C := by
    rw [← Set.inter_union_distrib_left]
    exact Set.inter_eq_self_of_subset_left (fun _ _ => cov _)
  rw [← e,Set.image_union]
  exact (part a ha).union (part b hb)

variable {Q A B : Scheme.{0}}

lemma outer (k : B ⟶ Q) [IsOpenImmersion k] {π : Q ⟶ S} [IsSeparated π]
    {L : B.Opens} (h : Core (k ≫ π) L) :
    ∃ D : Q.Opens, k ⁻¹ᵁ D = L ∧ ∀ q, q ∈ k.opensRange ∨ q ∈ D := by
  obtain ⟨Z,z,hz,r⟩ := h
  rw [← Category.assoc] at hz
  have := IsProper.of_comp (z ≫ k) π
  refine ⟨⟨_,(z ≫ k).isClosedMap.isClosed_range.isOpen_compl⟩,?_, fun q =>
    or_iff_not_imp_left.mpr fun h ⟨x,e⟩ => h ⟨z x,e⟩⟩
  apply SetLike.coe_injective
  change k ⁻¹' (Set.range (k ∘ z))ᶜ = (L : Set B)
  rw [Set.range_comp,Set.preimage_compl,Set.preimage_image_eq _ k.isOpenEmbedding.injective,
    r,compl_compl]

/-- Contract Q along the given proper map on B. The result is still proper,
absorbs A and is locally unchanged off the inverse image of the core.
We record this last conclusion as preservation of any open subspace V there. -/
lemma contract [S.IsSeparated] [A.IsSeparated] {α : A ⟶ S} [LocallyOfFiniteType α]
    {C : A.Opens} (core : Core α C)
    {k : B ⟶ Q} [IsOpenImmersion k] {t : B ⟶ A} [IsProper t] [IsIso (t ∣_ C)]
    {π : Q ⟶ S} [IsProper π] (e : k ≫ π = t ≫ α)
    (c : V ⟶ Q) [IsOpenImmersion c] (hc : k ⁻¹ᵁ c.opensRange ≤ t ⁻¹ᵁ C) :
    ∃ (N : Scheme) (a : A ⟶ N) (_ : IsOpenImmersion a) (n : Q ⟶ N) (s : N ⟶ S),
      IsProper s ∧ a ≫ s = α ∧ n ≫ s = π ∧
      k ≫ n = t ≫ a ∧ n ⁻¹ᵁ a.opensRange = k.opensRange ∧ IsOpenImmersion (c ≫ n) := by
  let L := t ⁻¹ᵁ C
  obtain ⟨D,eq,cov⟩ := outer k (π := π) (L := L) (by rw [e]; exact core.pull t)
  obtain ⟨j,ej⟩ := factor_open (L.ι ≫ k) D (fun z => eq.ge z.2)
  have := oi j D.ι (by rw [ej]; infer_instance)

  have old : Union L.ι j k D.ι := ⟨(IsOpenImmersion.isPullback j L.ι D.ι k ej.symm
    (by rw [Opens.opensRange_ι,Opens.opensRange_ι,eq])).flip,
    fun q => (cov q).imp_right (fun h => ⟨⟨q,h⟩,rfl⟩)⟩
  have := sep π
  have := sep D.ι
  have : IsOpenImmersion (L.ι ≫ t) := OpenOver.of_iso (inferInstance : IsIso (t ∣_ C))
  obtain ⟨N,a,d,_,_,h⟩ := glue (L.ι ≫ t) j
  obtain ⟨s,sa,sd⟩ := h.desc (u := α) (v := D.ι ≫ π) (by
    rw [Category.assoc, ← e, ← Category.assoc, ← ej, Category.assoc])
  have := h.lft s (by rw [sa]; infer_instance) (by rw [sd]; infer_instance)
  have := h.sep (Graph.flip (Graph.base (Graph.proper k t) old.pb.flip rfl)) s
  obtain ⟨n,nk,nd⟩ := old.desc ((Category.assoc L.ι t a).symm.trans h.pb.w)
  have ns : n ≫ s = π := old.ext
    (by rw [← Category.assoc,nk,Category.assoc,sa,e]) (by rw [← Category.assoc,nd,sd])

  have : UniversallyClosed s := by
    obtain ⟨Z,z,hz,r⟩ := core
    apply uc s (z ≫ a) n (by rw [Category.assoc,sa]; exact hz) (by rw [ns]; infer_instance)

    intro x
    rcases h.cov x with ⟨x,rfl⟩|⟨y,rfl⟩
    · by_cases hx : x ∈ C
      · obtain ⟨y,hy⟩ := (t ∣_ C).surjective ⟨x,hx⟩
        have he : t (L.ι y) = x := by
          rw [← Hom.comp_apply, ← morphismRestrict_ι, Hom.comp_apply,hy]; rfl
        exact .inr ⟨k (L.ι y), by rw [← Hom.comp_apply, nk, Hom.comp_apply, he]⟩
      obtain ⟨y,rfl⟩ := r.ge hx
      exact .inl ⟨y,rfl⟩
    exact .inr ⟨D.ι y,by rw [← Hom.comp_apply,nd]⟩
  refine ⟨_,a,inferInstance,n,s,⟨⟩,sa,ns,nk,le_antisymm ?_ (into nk),?_⟩
  · intro q hq
    rcases old.cov q with h | ⟨x,rfl⟩
    · exact h
    change (D.ι ≫ n) x ∈ a.opensRange at hq
    rw [nd] at hq
    exact (range_pb old.pb).ge ((range_pb h.pb).le hq)
  · have l : k ⁻¹ᵁ c.opensRange ≤ k ⁻¹ᵁ D := hc.trans eq.ge
    obtain ⟨v,ev⟩ := factor_open c D (fun x =>
      (cov (c x)).elim (by rintro ⟨b,hb⟩; rw [← hb]; exact l ⟨x,hb.symm⟩) id)
    have := oi v D.ι (by rw [ev]; infer_instance)
    rw [← ev,Category.assoc,nd]; infer_instance

/-- Compactifiability is preserved under separated union. -/
theorem hasCompactification_union [S.IsSeparated] [CompactSpace S] [X.IsSeparated]
    [CompactSpace U] [CompactSpace V] [CompactSpace W]
    {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]
    {u : U ⟶ X} {v : V ⟶ X} [IsOpenImmersion u] [IsOpenImmersion v]
    (h : Union i j u v)
    (f : X ⟶ S) [LocallyOfFiniteType f] (hu : HasCompactification (u ≫ f)) (hv : HasCompactification (v ≫ f)) :
    HasCompactification f := by
  have := sep v
  obtain ⟨A,B,Q,a,α,C,c,π,w,k,t,_,_,_,_,_,au,core,cuts,_,cv,_,_,e,b,_⟩ :=
    exists_commonModification (Graph.pull h.pb) (h.pb.w_assoc f) hu hv
  obtain ⟨N,d,_,n,s,_,sd,sn,nk,eq,_⟩ := contract core e c (by
    rw [b.onU, ← b.onW]
    exact fun _ hx => ((cap cuts).ge hx).2)

  have comm : i ≫ a ≫ d = j ≫ c ≫ n := by
    rw [← Category.assoc, ← b.right, ← Category.assoc j c, ← b.left,
      Category.assoc, Category.assoc, nk]
  have pb : IsPullback i j (a ≫ d) (c ≫ n) :=
    IsOpenImmersion.isPullback _ _ _ _ comm.symm
      (le_antisymm (by
        rw [← range_pb b.pb.flip, ← eq, ← Hom.comp_preimage]
        rintro x ⟨y,r⟩; exact ⟨a y,r⟩)
      (into comm.symm))

  obtain ⟨x,xu,xv⟩ := h.desc comm
  have : IsOpenImmersion (u ≫ x) := by rw [xu]; infer_instance
  have : IsOpenImmersion (v ≫ x) := by rw [xv]; infer_instance
  exact ⟨_,x,s,h.openImm x (by rw [xu,xv]; exact pb),inferInstance,
    h.ext (by rw [← Category.assoc,xu,Category.assoc,sd,au])
      (by rw [← Category.assoc,xv,Category.assoc,sn,cv])⟩

lemma hasCompactification_cover [S.IsSeparated] [CompactSpace S] [X.IsSeparated]
    [CompactSpace U] [CompactSpace V]
    (u : U ⟶ X) (v : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (cov : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (f : X ⟶ S) [LocallyOfFiniteType f] (hu : HasCompactification (u ≫ f)) (hv : HasCompactification (v ≫ f)) :
    HasCompactification f :=
  have := sep u
  have := compact (pullback.fst u v)
  hasCompactification_union ⟨.of_hasPullback u v,cov⟩ f hu hv

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
