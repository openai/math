module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Basic

/-!
# Compact support localization

Via a compactified triple. For closed Z in X, open complement U, fix a
compactification of X with boundary D. We enlarge to a boundary for U given
by a compactification of Z with boundary D (schematic union). The cofiber
sequence calculation gives

`Hc U → Hc X → Hc Z → Hc U` (last arrow degree +1).
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.SFT.CModel

open Limits

variable {S T : Scheme.{0}} {X U Z : SFT S} {i : Z ⟶ X} {j : U ⟶ X} {M : X.CModel}

/-- An enlargement compactifying the closed subset. -/
structure Cap (M : X.CModel) (closedMap : Z ⟶ X) (j : U ⟶ X)
    extends M.Enlarge j where
  z : Z ⟶ E
  facZ : z ≫ b = closedMap ≫ M.j
  pairZ : TruePair toEnlarge.i z

namespace Cap

variable (c : M.Cap i j)

abbrev zModel : Z.CModel where
  P := c.E
  D := M.D
  j := c.z
  b := c.i
  proper := by rw [← c.b.over]; infer_instance
  pair := c.pairZ

def zExt : c.zModel.Ext M i.x where
  p := c.b.x
  d := Hom.x (𝟙 _)
  inside := congrArg Hom.hom c.facZ
  boundary := by rw [Hom.x_hom, Hom.x_hom, id_hom, Category.id_comp]; exact congrArg Hom.hom c.fac

/-- The two parts schematically generate. -/
def Minimal : Prop :=
  IsSchemeTheoreticallyDominant (coprod.desc c.z.hom c.i.hom)

end Cap

/-! ### Schematic union -/

open Set

private lemma qc {A B C : Scheme.{0}} (f : A ⟶ C) (g : B ⟶ C)
    [QuasiCompact f] [QuasiCompact g] :
    QuasiCompact (coprod.desc f g) where
  isCompact_preimage K ho hc := by
    let W := (coprod.desc f g ⁻¹' K)
    let l : A ⟶ A ⨿ B := coprod.inl
    let r : B ⟶ A ⨿ B := coprod.inr
    have h : l '' (l ⁻¹' W) ∪ r '' (r ⁻¹' W) = W := by
      rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range,
        ← inter_union_distrib_left]
      have hr : range l ∪ range r = univ := (isCompl_range_inl_inr A B).sup_eq_top
      rw [hr,inter_univ]
    change l '' ((l ≫ coprod.desc f g) ⁻¹' K) ∪
      r '' ((r ≫ coprod.desc f g) ⁻¹' K) = W at h
    rw [coprod.inl_desc,coprod.inr_desc] at h
    change IsCompact W
    rw [← h]
    exact ((QuasiCompact.isCompact_preimage K ho hc).image l.continuous).union
      ((QuasiCompact.isCompact_preimage K ho hc).image r.continuous)

private lemma open_part (i : Z ⟶ X) [IsClosedImmersion i.hom]
    (M : X.CModel) {E : Scheme.{0}}
    (s : Z.X ⨿ M.D.X ⟶ E) (b : E ⟶ M.P.X) [QuasiCompact s]
    [IsSchemeTheoreticallyDominant s] [IsClosedImmersion b]
    (l : (coprod.inl ≫ s) ≫ b = i.hom ≫ M.j.hom)
    (r : (coprod.inr ≫ s) ≫ b = M.b.hom) :
    IsPullback (coprod.inl ≫ s) i.hom b M.j.hom := by
  have sq : IsPullback coprod.inl i.hom (s ≫ b) M.j.hom := by
    refine (IsOpenImmersion.isPullback _ _ _ _ (by rwa [← Category.assoc])
      (SetLike.coe_injective ?_)).flip
    change _ ⁻¹' range M.j.hom = range _
    apply le_antisymm
    · intro x hx
      obtain ⟨a | a,rfl⟩ := (coprodMk _ _).surjective x
      · exact ⟨_,(coprodMk_inl ..).symm⟩
      rw [coprodMk_inr,mem_preimage,← Scheme.Hom.comp_apply,
        ← Category.assoc,r,M.pair.range] at hx
      exact (hx (mem_range_self a)).elim
    · rintro _ ⟨x,rfl⟩
      rw [mem_preimage,← Scheme.Hom.comp_apply,← Category.assoc,l]
      exact ⟨_,rfl⟩
  let g := pullback.lift _ _ l
  have pb : IsPullback coprod.inl g s (pullback.fst b M.j.hom) :=
    IsPullback.of_bot (by rw [pullback.lift_snd]; exact sq)
      (pullback.lift_fst ..).symm (IsPullback.of_hasPullback ..)
  have := IsSchemeTheoreticallyDominant.of_isPullback pb
  have : IsClosedImmersion (g ≫ pullback.snd _ _) := by
    rw [pullback.lift_snd]
    infer_instance
  have := IsClosedImmersion.of_comp g (pullback.snd _ _)
  have := IsSchemeTheoreticallyDominant.isIso g
  exact .of_iso_pullback ⟨l⟩ (asIso g) (pullback.lift_fst ..) (pullback.lift_snd ..)

lemma exists_cap (M : X.CModel) (h : TruePair i j) :
    ∃ c : M.Cap i j, c.Minimal := by
  have := h.closed
  have := h.openImm
  let f := coprod.desc (i.hom ≫ M.j.hom) M.b.hom
  have : QuasiCompact f := qc _ _
  let E : SFT S := { X := f.image, π := f.imageι ≫ M.P.π, sft := {} }
  let b : E ⟶ M.P := ⟨f.imageι,rfl⟩
  have : IsClosedImmersion b.hom := inferInstanceAs (IsClosedImmersion f.imageι)
  have l : (coprod.inl ≫ f.toImage) ≫ f.imageι = i.hom ≫ M.j.hom := by
    rw [Category.assoc,f.toImage_imageι,coprod.inl_desc]
  have r : (coprod.inr ≫ f.toImage) ≫ f.imageι = M.b.hom := by
    rw [Category.assoc,f.toImage_imageι,coprod.inr_desc]
  let z : Z ⟶ E := ⟨coprod.inl ≫ f.toImage, by
    change _ ≫ f.imageι ≫ M.P.π = _
    rw [← Category.assoc,l]; simp⟩
  let d : M.D ⟶ E := ⟨coprod.inr ≫ f.toImage, by
    change _ ≫ f.imageι ≫ M.P.π = _
    rw [← Category.assoc,r]; simp⟩
  have pb : IsPullback z.hom i.hom b.hom M.j.hom :=
    open_part i M f.toImage f.imageι l r
  have db : d.hom ≫ b.hom = M.b.hom := r
  have pairZ : TruePair d z := by
    have : IsClosedImmersion (d.hom ≫ b.hom) := by rw [db]; infer_instance
    refine ⟨.of_comp _ b.hom,MorphismProperty.of_isPullback pb.flip inferInstance,?_⟩
    rw [range_cart_sq pb,M.pair.range,preimage_compl,← db]
    change (b.hom ⁻¹' range (b.hom ∘ d.hom))ᶜ = _
    rw [range_comp, preimage_image_eq _ b.hom.isClosedEmbedding.injective]
  have pair : TruePair b (j ≫ M.j) := by
    refine ⟨inferInstance,by rw [comp_hom]; infer_instance,?_⟩
    change range (M.j.hom ∘ j.hom) = _
    rw [range_comp,h.range,range_cart_sq pb.flip,← preimage_compl,
      image_preimage_eq_inter_range,M.pair.range,inter_eq_left]
    apply compl_le_compl
    rw [← db]
    rintro _ ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  refine ⟨⟨⟨E,d,b,Hom.ext r,_,rfl,pair⟩,z,Hom.ext l,pairZ⟩,?_⟩
  change IsSchemeTheoreticallyDominant (coprod.desc
    (coprod.inl ≫ f.toImage) (coprod.inr ≫ f.toImage))
  have eq : coprod.desc (coprod.inl ≫ f.toImage) (coprod.inr ≫ f.toImage) = _ :=
    coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
  rw [eq]
  infer_instance

namespace Cap

variable {X' U' Z' : SFT T} {i' : Z' ⟶ X'} {j' : U' ⟶ X'} {N : X'.CModel}
  {c : M.Cap i j} (c' : N.Cap i' j') {u : S ⟶ T}

lemma Minimal.exists_ext (h : c.Minimal)
    {f : XHom u X X'} {g : XHom u Z Z'} {k : XHom u U U'}
    (hg : i.hom ≫ f.hom = g.hom ≫ i'.hom) (hk : j.hom ≫ f.hom = k.hom ≫ j'.hom)
    (a : M.Ext N f) :
    ∃ (d : c.model.Ext c'.model k) (e : c.zModel.Ext c'.zModel g), d.d = e.p := by
  unfold Minimal at h
  have ez : c.z.hom ≫ c.b.hom ≫ a.p.hom = (g.hom ≫ c'.z.hom) ≫ c'.b.hom := by
    rw [← Category.assoc, ← comp_hom, c.facZ,comp_hom, Category.assoc,a.inside,
      ← Category.assoc, hg, Category.assoc, Category.assoc,
      ← comp_hom, ← c'.facZ]
    rfl
  have ei : c.i.hom ≫ c.b.hom ≫ a.p.hom = (a.d.hom ≫ c'.i.hom) ≫ c'.b.hom := by
    rw [← Category.assoc, ← comp_hom,c.fac,a.boundary,Category.assoc, ← comp_hom,c'.fac]
  obtain ⟨m,hm⟩ := IsSchemeTheoreticallyDominant.exists_lift
    (coprod.desc c.z.hom c.i.hom) (c.b.hom ≫ a.p.hom)
    (coprod.desc (g.hom ≫ c'.z.hom) (a.d.hom ≫ c'.i.hom)) c'.b.hom
    (coprod.hom_ext
      (by rw [coprod.inl_desc_assoc,coprod.inl_desc_assoc,ez])
      (by rw [coprod.inr_desc_assoc,coprod.inr_desc_assoc,ei]))
  let b : XHom u c.E c'.E := ⟨m,by
    rw [← c'.b.over, ← Category.assoc,hm]
    simp⟩
  refine ⟨⟨a.p,b,?_,hm.symm⟩,⟨b,a.d,?_,?_⟩,rfl⟩
  · change c.inc.hom ≫ _ = _ ≫ c'.inc.hom
    rw [c.inc_eq,c'.inc_eq,comp_hom,Category.assoc,a.inside,
      ← Category.assoc,hk,Category.assoc]; rfl
  · rw [← cancel_mono c'.b.hom,Category.assoc]
    change _ ≫ m ≫ _ = _
    rw [hm]; exact ez
  · rw [← cancel_mono c'.b.hom,Category.assoc]
    change _ ≫ m ≫ _ = _
    rw [hm]; exact ei

end Cap
end AlgebraicGeometry.SFT.CModel

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports

open AlgebraicGeometry SFT
universe l m

variable {S T : Scheme.{0}} (F : CompactSupports.{l} S) {G : CompactSupports.{m} T}
  {X Z U : SFT S} {i : Z ⟶ X} {j : U ⟶ X} {M : X.CModel}
  {X' Z' U' : SFT T} {i' : Z' ⟶ X'} {j' : U' ⟶ X'} {N : X'.CModel}
  {u : S ⟶ T} (t : Tr u F G)

/-! ### Operations involving a model's boundary -/

def image (M : X.CModel) (n : ℤ) : F.H X n →+ (F.abs M.P).H n :=
  ((Cx.fiber.π _).H n).comp (F.eval M n).toAddMonoidHom

def edge (M : X.CModel) {n r : ℤ} (e : n+1=r) : (F.abs M.D).H n →+ F.H X r :=
  (F.eval M r).symm.toAddMonoidHom.comp (Cx.fiber.δ _ e)

lemma eval_edge (M : X.CModel) {n r} (e : n+1=r) (x : (F.abs M.D).H n) :
    F.eval M r (F.edge M e x) = Cx.fiber.δ _ e x :=
  (F.eval M r).apply_symm_apply _

variable {F} {f : XHom u X X'} {n r : ℤ}

lemma Tr.image_pull (a : M.Ext N f) (x : G.H X' n) :
    F.image M n (t.pull f n x) = (t.res a.p).H n (G.image N n x) := by
  change (Cx.fiber.π _).H n (F.eval M n _) =
    (t.res a.p).H n ((Cx.fiber.π _).H n (G.eval N n _))
  rw [t.eval_pull a, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    level,relMap,Cx.fiber.π_map,Cx.Hom.comp_H]
  rfl

lemma Tr.pull_edge (a : M.Ext N f) (e : n+1=r) (x : (G.abs N.D).H n) :
    t.pull f r (G.edge N e x) = F.edge M e ((t.res a.d).H n x) := by
  apply (F.eval M r).injective
  rw [t.eval_pull a,eval_edge,eval_edge]
  exact (Cx.fiber.naturality _ _ (t.square _ _ a.boundary) e x).symm

variable (F)

lemma image_push (k : M.Enlarge j) (x : F.H U n) :
    F.image M n (F.push j n x) = F.image k.model n x := by
  change (Cx.fiber.π _).H n (F.eval M n _) = _
  rw [F.eval_push k, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    raise, Cx.fiber.π_map]
  simp only [Cx.Hom.id_comp]; rfl

private def capMap (c : M.Cap i j) (e : n+1=r) : F.H Z n →+ F.H U r :=
  (F.edge c.model e).comp (F.image c.zModel n)

variable {F} {g : XHom u Z Z'} {k : XHom u U U'}

private lemma Tr.pull_capMap {c : M.Cap i j} (hc : c.Minimal)
    (c' : N.Cap i' j') (a : M.Ext N f)
    (hg : i.hom ≫ f.hom = g.hom ≫ i'.hom)
    (hk : j.hom ≫ f.hom = k.hom ≫ j'.hom)
    (e : n+1=r) (x : G.H Z' n) :
    t.pull k r (G.capMap c' e x) = F.capMap c e (t.pull g n x) := by
  obtain ⟨p,q,h⟩ := hc.exists_ext c' hg hk a
  rw [capMap,capMap,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,t.pull_edge p,
      t.image_pull q,h]

variable (F)

private lemma capMap_ref {L : X.CModel} (a : M.Ref L)
    {c : M.Cap i j} (hc : c.Minimal) (d : L.Cap i j) (e : n+1=r) :
    F.capMap c e = F.capMap d e := by
  have := c.model.compactifiable
  have := c.zModel.compactifiable
  ext x
  have h : F.pull (𝟙 U) r (F.capMap d e x) = F.capMap c e (F.pull (𝟙 Z) n x) :=
    F.id.pull_capMap hc d a (by simp) (by simp) e x
  simpa using h.symm

/-- Localization boundary. For use when `TruePair i j`. -/
@[no_expose] def δ (i : Z ⟶ X) (j : U ⟶ X) ⦃n r : ℤ⦄ (e : n+1=r) :
    F.H Z n →+ F.H U r :=
  orZero fun h => ∃ (M : X.CModel) (c : M.Cap i j), h = F.capMap c e

private lemma δ_eq_capMap (h : TruePair i j) (c : M.Cap i j) (e : n+1=r) :
    F.δ i j e = F.capMap c e := by
  refine orZero_eq ⟨M,c,rfl⟩ ?_
  rintro _ ⟨N,d,rfl⟩
  obtain ⟨K,_,_,⟨a⟩,⟨b⟩⟩ := M.common N
  obtain ⟨l,hl⟩ := K.exists_cap h
  rw [← F.capMap_ref a hl c, ← F.capMap_ref b hl d]

lemma δ_eq (h : TruePair i j) (c : M.Cap i j) (e : n+1=r) (x : F.H Z n) :
    F.δ i j e x = F.edge c.model e (F.image c.zModel n x) := by
  rw [F.δ_eq_capMap h c]; rfl

variable {F}

/-- Naturality of localization boundary; the closed-part square need not
be cartesian, it suffices that the interiors also match. -/
lemma Tr.pull_δ [X.Compactifiable] [X'.Compactifiable]
    (h : TruePair i j) (h' : TruePair i' j') (hf : f.Proper)
    (hg : i.hom ≫ f.hom = g.hom ≫ i'.hom)
    (hk : j.hom ≫ f.hom = k.hom ≫ j'.hom)
    (e : n+1=r) (x : G.H Z' n) :
    t.pull k r (G.δ i' j' e x) = F.δ i j e (t.pull g n x) := by
  obtain ⟨N⟩ := X'.nonempty_cModel
  obtain ⟨M,⟨a⟩⟩ := N.exists_ext hf
  obtain ⟨c,hc⟩ := M.exists_cap h
  obtain ⟨d,_⟩ := N.exists_cap h'
  rw [G.δ_eq_capMap h' d,F.δ_eq_capMap h c]
  exact t.pull_capMap hc d a hg hk e x

variable (F)

private lemma transport_exact
    {A B C A' B' C' : Type l} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {a : A ≃+ A'} {b : B ≃+ B'} {c : C ≃+ C'}
    {f : A →+ B} {g : B →+ C} {f' : A' →+ B'} {g' : B' →+ C'}
    (h : ∀ x, b (f x) = f' (a x)) (h' : ∀ x, c (g x) = g' (b x)) :
    Function.Exact f' g' → Function.Exact f g :=
  Function.Exact.of_ladder_addEquiv_of_exact' a b c
    (AddMonoidHom.ext fun x => (h x).symm)
    (AddMonoidHom.ext fun x => (h' x).symm)

/-- Compact-support localization long exact sequence. -/
lemma localization [X.Compactifiable] (h : TruePair i j) :
    Cx.LES (F.push j) (F.pull i) (F.δ i j) := by
  obtain ⟨M⟩ := X.nonempty_cModel
  obtain ⟨c,_⟩ := M.exists_cap h
  have w : (F.res c.i).comp (F.res c.b) = F.res M.b := by
    rw [← res_comp,c.fac]
  have hw : F.id.level c.zExt = Cx.fiber.Triple.right w := by
    unfold Tr.level Tr.relMap Cx.fiber.Triple.right
    congr 1
    exact F.res_id _
  have he {n} (x : F.H X n) :
      F.eval c.zModel n (F.pull i n x) =
        (Cx.fiber.Triple.right w).H n (F.eval M n x) := by
    rw [pull,F.id.eval_pull c.zExt,hw]
  have he' {n r} (e : n+1=r) (x : F.H Z n) :
      F.eval c.model r (F.δ i j e x) =
        ((Cx.fiber.δ (F.res c.b) e).comp ((Cx.fiber.π (F.res c.i)).H n))
          (F.eval c.zModel n x) := by
    rw [F.δ_eq h c,eval_edge]; rfl
  exact {
    left := fun _ _ e =>
      transport_exact (he' e) (F.eval_push c.toEnlarge) ((Cx.fiber.triple w).left e)
    mid := fun n =>
      transport_exact (F.eval_push c.toEnlarge) he ((Cx.fiber.triple w).mid n)
    right := fun _ _ e =>
      transport_exact he (he' e) ((Cx.fiber.triple w).right e)
  }

/-- Shrinking only on the closed part. -/
lemma δ_of_open {Xs Zs : SFT S} {is : Zs ⟶ Xs} {js : U ⟶ Xs}
    (hs : TruePair is js) [X.Compactifiable] (h : TruePair i j)
    (f : Xs ⟶ X) (g : Zs ⟶ Z)
    [IsOpenImmersion f.hom] [IsOpenImmersion g.hom]
    (ef : js ≫ f = j) (eg : is ≫ f = g ≫ i)
    (e : n+1=r) (x : F.H Zs n) :
    F.δ is js e x = F.δ i j e (F.push g n x) := by
  obtain ⟨M,_⟩ := X.exists_reduced_cModel
  obtain ⟨c,_⟩ := M.exists_cap h
  -- D ⊆ D' ⊆ E
  obtain ⟨k,_⟩ := M.exists_enlarge f
  have ejs : js ≫ k.inc = c.inc := by
    rw [k.inc_eq,c.inc_eq, ← Category.assoc,ef]
  obtain ⟨l,hl⟩ := SFT.exists_lift_of_reduced k.b c.b (by
    rw [← Set.compl_subset_compl, ← k.pair.range, ← c.pair.range, ← ejs]
    rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩)
  have ez : (g ≫ c.z) ≫ c.b = is ≫ k.inc := by
    rw [Category.assoc,c.facZ,k.inc_eq, ← Category.assoc, ← eg,Category.assoc]
  have : IsClosedImmersion l.hom :=
    have : IsClosedImmersion (l.hom ≫ c.b.hom) := by
      rw [← comp_hom, hl]; infer_instance
    .of_comp _ c.b.hom
  have hp : TruePair l (g ≫ c.z) := by
    have := c.pairZ.openImm
    refine ⟨inferInstance,by rw [comp_hom]; infer_instance,?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨z,rfl⟩ ⟨d,hd⟩
      have hm : k.inc.hom (is.hom z) ∈ Set.range k.inc.hom := ⟨_,rfl⟩
      rw [k.pair.range] at hm
      apply hm
      refine ⟨d,?_⟩
      rw [← hl,comp_hom, Scheme.Hom.comp_apply,hd,
        ← Scheme.Hom.comp_apply, ← comp_hom, ez]
      rfl
    · intro a ha
      have : c.b.hom a ∈ Set.range k.inc.hom := by
        rw [k.pair.range, ← hl]
        rintro ⟨d,e⟩
        exact ha ⟨d,c.b.hom.isClosedEmbedding.injective e⟩
      obtain ⟨b,hb⟩ := this
      have : b ∈ Set.range is.hom := by
        rw [← compl_compl (Set.range is.hom), ← hs.range]
        rintro ⟨u,rfl⟩
        exact (show c.b.hom a ∈ (Set.range c.b.hom)ᶜ from
          c.pair.range.le ⟨u,by rw [← ejs]; exact hb⟩) ⟨_,rfl⟩
      obtain ⟨z,rfl⟩ := this
      exact ⟨z,c.b.hom.isClosedEmbedding.injective
        (by rw [← Scheme.Hom.comp_apply, ← comp_hom, ez]; exact hb)⟩
  have hl' : k.i ≫ l = c.i := by
    apply SFT.Hom.ext
    rw [← cancel_mono c.b.hom, ← comp_hom, ← comp_hom, Category.assoc, hl, k.fac, c.fac]
  let cs : k.model.Cap is js :=
    ⟨⟨c.E,l,c.b,hl,c.inc,ejs.symm,c.pair⟩,g ≫ c.z,ez,hp⟩
  let p : c.zModel.Enlarge g :=
    ⟨k.E,k.i,l,hl',g ≫ c.z,rfl,hp⟩
  rw [F.δ_eq hs cs, F.δ_eq h c,F.image_push p]

/-- The compact boundary for the pair of a model agrees with the relative
boundary calculated on that model. -/
lemma δ_model (M : X.CModel) (e : n+1=r) (x : F.H M.D n) :
    F.δ M.b M.j e x = F.edge M e (F.forget M.D n x) := by
  let L := M.D.closedModel
  have empty : IsEmpty L.D.X := ⟨fun d => by
    have h : L.b.hom d ∈ Set.range L.j.hom := ⟨_,rfl⟩
    rw [L.pair.range] at h
    exact h (Set.mem_range_self d)⟩
  have hp : TruePair (L.b ≫ M.b) (𝟙 M.P) := by
    refine ⟨by rw [comp_hom]; infer_instance,by rw [id_hom]; infer_instance,?_⟩
    ext a
    exact iff_of_true ⟨a,rfl⟩ (by rintro ⟨d,_⟩; exact empty.false d)
  let N : M.P.CModel := ⟨M.P,L.D,_,_,hp⟩
  let c : N.Cap M.b M.j :=
    ⟨⟨M.D,L.b,M.b,rfl,M.j,(Category.comp_id _).symm,M.pair⟩,
      𝟙 _,(Category.id_comp _).trans (Category.comp_id _).symm,L.pair⟩
  rw [F.δ_eq M.pair c,F.forget_eq L]
  have : F.res L.j = _ := F.res_id M.D
  rw [this]
  change F.edge M e _ = F.edge M e ((Cx.Hom.id (F.abs M.D)).H n _)
  rw [Cx.Hom.id_H]
  rfl

/-! ### Some more transfer API -/

end OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports

open AlgebraicGeometry SFT

universe l m n

variable {S T : Scheme.{0}}
  {X Y Z : SFT S} {X' : SFT T} {u : S ⟶ T}
  {F : CompactSupports.{l} S} {G : CompactSupports.{m} S} {J : CompactSupports.{n} S} {K : CompactSupports.{m} T}

namespace Tr

lemma bijective_pull_of_level (t : Tr u F K)
    {M : X.CModel} {N : X'.CModel} {f : XHom u X X'} (a : M.Ext N f) (i : ℤ)
    (h : Function.Bijective ((t.level a).H i)) :
    Function.Bijective (t.pull f i) := by
  rw [← Function.Bijective.of_comp_iff' (F.eval M i).bijective]
  have : (F.eval M i) ∘ (t.pull f i) = ((t.level a).H i) ∘ (K.eval N i) :=
    funext (t.eval_pull a)
  rw [this]
  exact h.comp (K.eval N i).bijective

lemma bijective_cart (t : Tr u F K)
    (h : ∀ {P : SFT S} {Q : SFT T} [IsProper Q.π]
      (c : Cart u P Q), (t.res c.x).Qiso)
    [X'.Compactifiable] (c : Cart u X X') (i : ℤ) :
    Function.Bijective (t.pull c.x i) := by
  obtain ⟨N⟩ := X'.nonempty_cModel
  exact t.bijective_pull_of_level (N.bcExt c) i
    (Cx.fiber.qiso_map (t.square _ _ (N.bcExt c).boundary)
      (h (N.P.cart u)) (h (N.D.cart u)) i)

variable (t : Tr (𝟙 S) F G)

/-- Coefficient map. -/
def coeff (X : SFT S) (i : ℤ) : G.H X i →+ F.H X i :=
  t.pull (Hom.x (𝟙 X)) i

def resId (X : SFT S) : G.abs X ⟶ₖ F.abs X :=
  t.res (Hom.x (𝟙 X))

lemma natural (a : X ⟶ Y) : (F.res a).comp (t.resId Y) = (t.resId X).comp (G.res a) :=
  t.square _ _ (by simp)

lemma eval_coeff (M : X.CModel) {i : ℤ} (x : G.H X i) :
    F.eval M i (t.coeff X i x) =
      (Cx.fiber.map _ _ (t.natural M.b)).H i (G.eval M i x) :=
  t.eval_pull M.refl x

lemma coeff_push [Y.Compactifiable] (j : X ⟶ Y) [IsOpenImmersion j.hom]
    {i} (x : G.H X i) :
    t.coeff Y i (G.push j i x) = F.push j i (t.coeff X i x) :=
  t.pull_push ((Cart.id Y).x_proper) (.id_vert _) x

lemma coeff_pull [X.Compactifiable] [Y.Compactifiable] (a : X ⟶ Y) [IsProper a.hom]
    {i} (x : G.H Y i) :
    t.coeff X i (G.pull a i x) = F.pull a i (t.coeff Y i x) :=
  (t.square_pull (Cart.id Y).x_proper (Cart.id X).x_proper (by simp) x).symm

lemma coeff_δ [X.Compactifiable] {b : Z ⟶ X} {j : Y ⟶ X} (h : TruePair b j)
    {n r} (e : n+1=r) (x : G.H Z n) :
    t.coeff Y r (G.δ b j e x) = F.δ b j e (t.coeff Z n x) :=
  t.pull_δ h h (Cart.id X).x_proper (by simp) (by simp) e x

lemma forget_coeff [X.Compactifiable] {i} (x : G.H X i) :
    F.forget X i (t.coeff X i x) = (t.resId X).H i (G.forget X i x) :=
  t.forget_pull (Cart.id X).x_proper x

lemma Seq.coeff {t : Tr (𝟙 S) F G} {s : Tr (𝟙 S) G J} {r : Tr (𝟙 S) F J} (h : Seq t s r)
    [X.Compactifiable] {i} (x : J.H X i) :
    t.coeff X i (s.coeff X i x) = r.coeff X i x :=
  h.pull (Cart.id X).x_proper (Cart.id X).x_proper (Category.id_comp _) x

@[simp] lemma id_coeff [X.Compactifiable] {i} (x : F.H X i) : F.id.coeff X i x = x :=
  F.pull_id x

end Tr
end OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports
