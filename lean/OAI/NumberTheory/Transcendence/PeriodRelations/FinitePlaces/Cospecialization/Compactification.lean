module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Compactification
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreLocus

/-!
# Span-shaped compactification models

Geometry ABI for external products in cospecialization.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry SFT

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization

variable {S T : Scheme.{0}} {X Y Z : SFT S}

structure Span (M : X.CModel) (N : Y.CModel) (L : Z.CModel) where
  fst : Z ⟶ X
  snd : Z ⟶ Y
  l : L.P ⟶ M.P
  r : L.P ⟶ N.P
  left : L.j ≫ l = fst ≫ M.j
  right : L.j ≫ r = snd ≫ N.j
  cover : Set.range L.b.hom ⊆
    l.hom ⁻¹' Set.range M.b.hom ∪ r.hom ⁻¹' Set.range N.b.hom

attribute [reassoc] Span.left Span.right

variable {M : X.CModel} {N : Y.CModel} {L : Z.CModel}

namespace Span

variable (s : Span M N L)

/-- Product both on interiors and on ambients. -/
def IsProd : Prop :=
  IsPullback s.fst.hom s.snd.hom X.π Y.π ∧ IsPullback s.l.hom s.r.hom M.P.π N.P.π

/-- Commutativity for spans under maps of compactification models. -/
structure Comm {u : S ⟶ T} {X' Y' Z' : SFT T}
    {M' : X'.CModel} {N' : Y'.CModel} {L' : Z'.CModel}
    (s : Span M N L) (t : Span M' N' L')
    {f : XHom u X X'} {g : XHom u Y Y'} {h : XHom u Z Z'}
    (a : M.Ext M' f) (b : N.Ext N' g) (c : L.Ext L' h) : Prop where
  fst : s.fst.hom ≫ f.hom = h.hom ≫ t.fst.hom
  snd : s.snd.hom ≫ g.hom = h.hom ≫ t.snd.hom
  left : s.l.hom ≫ a.p.hom = c.p.hom ≫ t.l.hom
  right : s.r.hom ≫ b.p.hom = c.p.hom ≫ t.r.hom

attribute [reassoc] Comm.fst Comm.snd Comm.left Comm.right

lemma range :
    Set.range L.j.hom =
      s.l.hom ⁻¹' Set.range M.j.hom ∩ s.r.hom ⁻¹' Set.range N.j.hom := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨s.fst.hom x, congr(($(s.left.symm)).hom x)⟩,
      ⟨s.snd.hom x, congr(($(s.right.symm)).hom x)⟩⟩
  rw [L.pair.range,M.pair.range,N.pair.range,
    Set.preimage_compl,Set.preimage_compl,← Set.compl_union]
  exact compl_le_compl s.cover

section Prod

variable (M N)

lemma proper : IsProper (M.P.prod N.P).π := by
  have : IsProper (SFT.fst M.P N.P).hom :=
    MorphismProperty.of_isPullback (prod_pb ..).flip inferInstance
  rw [← (SFT.fst M.P N.P).over]
  infer_instance

/-- Compactification on product. -/
@[implicit_reducible] def box : (X.prod Y).CModel :=
  have := proper M N
  .ofOpen (prodMap M.j N.j)

lemma range_box :
    Set.range (box M N).j.hom =
      (SFT.fst M.P N.P).hom ⁻¹' Set.range M.j.hom ∩
      (SFT.snd M.P N.P).hom ⁻¹' Set.range N.j.hom :=
  range_prodMap M.j N.j

/-- Product span. -/
@[implicit_reducible] def prod : Span M N (box M N) where
  fst := SFT.fst _ _
  snd := SFT.snd _ _
  l := SFT.fst _ _
  r := SFT.snd _ _
  left := prodMap_fst ..
  right := prodMap_snd ..
  cover := by
    rw [← Set.compl_subset_compl,← (box M N).pair.range,
      Set.compl_union, ← Set.preimage_compl, ← Set.preimage_compl,
      ← M.pair.range, ← N.pair.range]
    exact (range_box M N).ge

lemma isProd_prod : (prod M N).IsProd := ⟨prod_pb ..,prod_pb ..⟩

end Prod

section BC

variable {u : T ⟶ S} {X' Y' Z' : SFT T}
  (x : Cart u X' X) (y : Cart u Y' Y) (z : Cart u Z' Z)

lemma liftMap_isPullback {p : Z ⟶ X} {q : Z ⟶ Y}
    (h : IsPullback p.hom q.hom X.π Y.π) :
    IsPullback (z.liftMap x p).hom (z.liftMap y q).hom X'.π Y'.π := by
  apply IsPullback.of_right _ (by simp) x.pb
  rw [(z.comm_liftMap x p).eq, ← y.over]
  exact (z.comm_liftMap y q).pb.paste_horiz h

/-- Base-change of a span. -/
def bc : Span (M.bc x) (N.bc y) (L.bc z) where
  fst := z.liftMap x s.fst
  snd := z.liftMap y s.snd
  l := (L.P.cart u).liftMap (M.P.cart u) s.l
  r := (L.P.cart u).liftMap (N.P.cart u) s.r
  left := (z.liftMap_comp _ _ L.j s.l).trans ((congrArg _ s.left).trans
    (z.liftMap_comp x _ s.fst M.j).symm)
  right := (z.liftMap_comp _ _ L.j s.r).trans ((congrArg _ s.right).trans
    (z.liftMap_comp y _ s.snd N.j).symm)
  cover := by
    rw [(L.bcExt z).range_b,(M.bcExt x).range_b,(N.bcExt y).range_b,
      Set.preimage_preimage,Set.preimage_preimage]
    change _ ⊆
      (((L.P.cart u).liftMap (M.P.cart u) s.l).hom ≫ (M.P.cart u).hom) ⁻¹' Set.range M.b.hom ∪
      (((L.P.cart u).liftMap (N.P.cart u) s.r).hom ≫ (N.P.cart u).hom) ⁻¹' Set.range N.b.hom
    rw [(Cart.comm_liftMap ..).eq, (Cart.comm_liftMap ..).eq]
    exact Set.preimage_mono (f := (L.P.cart u).hom) s.cover

lemma isProd_bc (h : s.IsProd) : (s.bc x y z).IsProd :=
  ⟨liftMap_isPullback x y z h.1,
   liftMap_isPullback (M.P.cart u) (N.P.cart u) (L.P.cart u) h.2⟩

lemma comm_bc : (s.bc x y z).Comm s (M.bcExt x) (N.bcExt y) (L.bcExt z) where
  fst := (z.comm_liftMap x s.fst).eq
  snd := (z.comm_liftMap y s.snd).eq
  left := ((L.P.cart u).comm_liftMap (M.P.cart u) s.l).eq
  right := ((L.P.cart u).comm_liftMap (N.P.cart u) s.r).eq

end BC

/-- Product compactification on any chosen copy of the product. -/
lemma exists_prod (M : X.CModel) (N : Y.CModel) {p : Z ⟶ X} {q : Z ⟶ Y}
    (h : IsPullback p.hom q.hom X.π Y.π) :
    ∃ (L : Z.CModel) (s : Span M N L), s.fst = p ∧ s.snd = q ∧
      s.IsProd ∧ IsReduced L.D.X := by
  let a := pair p q
  have : IsIso a.hom := by
    have e : a.hom = h.isoPullback.hom := by
      apply Limits.pullback.hom_ext
      · simp
        exact congrArg Hom.hom (pair_fst p q)
      · simp
        exact congrArg Hom.hom (pair_snd p q)
    rw [e]
    exact h.isoPullback.isIso_hom
  let s := prod M N
  have : IsOpenImmersion (a ≫ (box M N).j).hom := by rw [comp_hom]; infer_instance
  let L := CModel.ofOpen (a ≫ (box M N).j)
  refine ⟨L,⟨p,q,s.l,s.r,?_,?_,?_⟩,rfl,rfl,⟨h, (isProd_prod M N).2⟩,inferInstance⟩
  · change (a ≫ _) ≫ _ = _
    rw [Category.assoc,s.left,← Category.assoc]
    exact congrArg (· ≫ M.j) (pair_fst p q)
  · change (a ≫ _) ≫ _ = _
    rw [Category.assoc,s.right,← Category.assoc]
    exact congrArg (· ≫ N.j) (pair_snd p q)
  · refine Set.Subset.trans ?_ s.cover
    rw [← Set.compl_subset_compl,← L.pair.range,← (box M N).pair.range]
    rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := a.hom.surjective x
    exact ⟨x,rfl⟩

lemma lift_ext {u : S ⟶ T} {X' Y' Z' : SFT T}
    {M' : X'.CModel} {N' : Y'.CModel} {L' : Z'.CModel}
    (t : Span M' N' L') (ht : t.IsProd)
    {f : XHom u X X'} {g : XHom u Y Y'} {h : XHom u Z Z'}
    (a : M.Ext M' f) (b : N.Ext N' g)
    (hf : s.fst.hom ≫ f.hom = h.hom ≫ t.fst.hom)
    (hg : s.snd.hom ≫ g.hom = h.hom ≫ t.snd.hom)
    [IsReduced L.D.X] :
    ∃ c : L.Ext L' h, s.Comm t a b c := by
  let p := a.p.pre s.l
  let q := b.p.pre s.r
  let f' := ht.2.lift p.hom q.hom (by rw [p.over,q.over])
  let h' : XHom u L.P L'.P := ⟨f',by
    rw [← t.l.over,← Category.assoc,ht.2.lift_fst,p.over]⟩
  have hl : h'.hom ≫ t.l.hom = s.l.hom ≫ a.p.hom := ht.2.lift_fst ..
  have hr : h'.hom ≫ t.r.hom = s.r.hom ≫ b.p.hom := ht.2.lift_snd ..
  have e : L.j.hom ≫ h'.hom = h.hom ≫ L'.j.hom := by
    apply ht.2.hom_ext
    · rw [Category.assoc,hl,← Category.assoc,← comp_hom,s.left,comp_hom,Category.assoc,
        a.inside,← Category.assoc,hf,Category.assoc,Category.assoc,← comp_hom,
        ← t.left,comp_hom]
    · rw [Category.assoc,hr,← Category.assoc,← comp_hom,s.right,comp_hom,Category.assoc,
        b.inside,← Category.assoc,hg,Category.assoc,Category.assoc,← comp_hom,
        ← t.right,comp_hom]
  have g : h'.hom ⁻¹' Set.range L'.j.hom = Set.range L.j.hom := by
    rw [s.range,t.range,Set.preimage_inter]
    change (h'.hom ≫ t.l.hom) ⁻¹' Set.range M'.j.hom ∩
      (h'.hom ≫ t.r.hom) ⁻¹' Set.range N'.j.hom = _
    rw [hl,hr,a.range,b.range]
    rfl
  obtain ⟨c,k⟩ := CModel.ext_of_pb (M := L) (N := L') (f := h) h'
    (IsOpenImmersion.isPullback _ _ _ _ e (SetLike.coe_injective g)).flip
  exact ⟨c,hf,hg,k.symm ▸ hl.symm,k.symm ▸ hr.symm⟩

/-- Common refinement in product spans. -/
lemma common {M' : X.CModel} {N' : Y.CModel} {L' : Z.CModel}
    (t : Span M' N' L') (hs : s.IsProd) (ht : t.IsProd)
    (hf : s.fst = t.fst) (hg : s.snd = t.snd) :
    ∃ (A : X.CModel) (B : Y.CModel) (C : Z.CModel) (r : Span A B C),
      r.IsProd ∧
      (∃ (a : A.Ref M) (b : B.Ref N) (c : C.Ref L), r.Comm s a b c) ∧
      (∃ (a : A.Ref M') (b : B.Ref N') (c : C.Ref L'), r.Comm t a b c) := by
  obtain ⟨A,_,_,⟨a⟩,⟨a'⟩⟩ := M.common M'
  obtain ⟨B,_,_,⟨b⟩,⟨b'⟩⟩ := N.common N'
  obtain ⟨C,r,fr,gr,hr,_⟩ := exists_prod A B hs.1
  exact ⟨A,B,C,r,hr,
    ⟨a,b,r.lift_ext s hs a b (by simp [fr]) (by simp [gr])⟩,
    ⟨a',b',r.lift_ext t ht a' b' (by simp [fr,hf]) (by simp [gr,hg])⟩⟩

end Span
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization
