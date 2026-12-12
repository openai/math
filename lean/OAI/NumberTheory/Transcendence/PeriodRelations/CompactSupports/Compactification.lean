module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Point.Density
public import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Compactification models

A small API in the language of `SFT`. Goal later compactly supported
cohomology via relative pairs. Context new paper 6.

* `XHom` maps across bases.
* `X.CModel` compactification with boundary. `X.Compactifiable`.
* Refinement via graph closure. In particular extensions for maps
  proper relative to the change of base.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.SFT

variable {S T V : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ V} {w : S ⟶ V}
  {X X' : SFT S} {Y Y' : SFT T} {Z : SFT V}

/-- An arrow of SFT schemes, over a map of bases. -/
@[ext] structure XHom (u : S ⟶ T) (X : SFT S) (Y : SFT T) where
  hom : X.X ⟶ Y.X
  over : hom ≫ Y.π = X.π ≫ u

attribute [reassoc (attr := simp)] XHom.over

@[simps] def Cart.x (c : Cart u X Y) : XHom u X Y :=
  ⟨c.hom,c.over⟩

@[simps] def Hom.x (f : X ⟶ X') : XHom (𝟙 S) X X' :=
  ⟨f.hom,by simp⟩

namespace XHom

@[simps] def ofId (f : XHom (𝟙 S) X X') : X ⟶ X' :=
  ⟨f.hom,by simp⟩

@[simp] lemma ofId_x (f : X ⟶ X') : (f.x).ofId = f := rfl
@[simp] lemma x_ofId (f : XHom (𝟙 S) X X') : f.ofId.x = f := rfl

variable (f : XHom u X Y)

@[simps] def comp (g : XHom v Y Z) (e : u ≫ v = w) : XHom w X Z :=
  ⟨f.hom ≫ g.hom,by simp [e]⟩

@[simps] def pre (a : X' ⟶ X) : XHom u X' Y :=
  ⟨a.hom ≫ f.hom,by simp⟩

@[simps] def post (b : Y ⟶ Y') : XHom u X Y' :=
  ⟨f.hom ≫ b.hom,by simp⟩

def lift {Y' : SFT S} (c : Cart u Y' Y) : X ⟶ Y' :=
  ⟨c.pb.lift f.hom X.π f.over,c.pb.lift_snd ..⟩

@[reassoc (attr := simp)] lemma lift_hom {Y' : SFT S} (c : Cart u Y' Y) :
    (f.lift c).hom ≫ c.hom = f.hom :=
  c.pb.lift_fst ..

/-- Proper to the base change. -/
def Proper : Prop := IsProper (f.lift (Y.cart u)).hom

lemma proper_iff {Y' : SFT S} (c : Cart u Y' Y) (a : X ⟶ Y')
    (h : a.hom ≫ c.hom = f.hom) :
    f.Proper ↔ IsProper a.hom := by
  let d := Y.cart u
  have : f.lift d = a ≫ (c.iso d).hom := d.hom_ext (by simp [h])
  rw [Proper, this, SFT.comp_hom, IsProper.comp_iff]

lemma Proper.lift {Y' : SFT S} {f : XHom u X Y} (h : f.Proper) (c : Cart u Y' Y) :
    IsProper (f.lift c).hom :=
  (proper_iff _ c _ (lift_hom ..)).mp h

lemma proper_of_proper [IsProper X.π] : f.Proper := by
  have : IsProper ((f.lift (Y.cart u)).hom ≫ _) :=
    (f.lift _).over.symm ▸ (inferInstance : IsProper X.π)
  exact IsProper.of_comp _ (baseChange _ _).π

lemma Proper.comp {f : XHom u X Y} {g : XHom v Y Z} (h : f.Proper)
    (h' : g.Proper) (e : u ≫ v = w) : (f.comp g e).Proper := by
  subst w
  let c := Z.cart v
  let d := (Z.baseChange v).cart u
  let a := Y.cart u
  have := h.lift a
  have := h'.lift c
  have : IsProper (a.liftMap d (g.lift c)).hom :=
    MorphismProperty.of_isPullback (a.comm_liftMap d (g.lift c)).pb inferInstance
  refine (proper_iff _ (d.comp c) (f.lift a ≫ a.liftMap d (g.lift c)) ?_).mpr ?_
  · simp
  rw [SFT.comp_hom]
  infer_instance

end XHom

lemma Cart.x_proper (c : Cart u X Y) : c.x.Proper :=
  (c.x.proper_iff c (𝟙 _) (by simp)).mpr (by simp; infer_instance)

lemma Hom.x_proper_iff (a : X ⟶ X') : a.x.Proper ↔ IsProper a.hom :=
  a.x.proper_iff (.id _) a (by simp)

lemma Hom.x_proper (a : X ⟶ X') [IsProper a.hom] : a.x.Proper :=
  a.x_proper_iff.mpr inferInstance

/-! ## Models -/

/-- A compactification pair with interior `X`. -/
structure CModel (X : SFT S) where
  P : SFT S
  D : SFT S
  b : D ⟶ P
  j : X ⟶ P
  [proper : IsProper P.π]
  pair : TruePair b j

attribute [instance] CModel.proper

namespace CModel

variable (M : X.CModel)

instance : IsOpenImmersion M.j.hom := M.pair.openImm
instance : IsClosedImmersion M.b.hom := M.pair.closed
instance : IsProper M.D.π := by
  rw [← M.b.over]
  infer_instance

/-- A model with reduced boundary. -/
@[implicit_reducible] def ofOpen {P : SFT S} (j : X ⟶ P) [IsOpenImmersion j.hom] [IsProper P.π] :
    X.CModel where
  P := P
  D := _
  b := _
  j := j
  pair := j.truePair_vanishingIdeal

instance {P : SFT S} (j : X ⟶ P) [IsOpenImmersion j.hom] [IsProper P.π] :
    IsReduced (ofOpen j).D.X := by
  dsimp [ofOpen, closedSub]
  infer_instance

/-- Extension to models. -/
structure Ext (N : Y.CModel) (f : XHom u X Y) where
  p : XHom u M.P N.P
  d : XHom u M.D N.D
  inside : M.j.hom ≫ p.hom = f.hom ≫ N.j.hom
  boundary : M.b.hom ≫ p.hom = d.hom ≫ N.b.hom

attribute [reassoc] Ext.inside Ext.boundary

namespace Ext

variable {M} {N : Y.CModel} {L : Z.CModel} {f : XHom u X Y} {g : XHom v Y Z}

lemma ext {a b : M.Ext N f} (e : a.p.hom = b.p.hom) : a = b := by
  have hp : a.p = b.p := XHom.ext e
  have hd : a.d = b.d := by
    apply XHom.ext
    rw [← cancel_mono N.b.hom, ← a.boundary, ← b.boundary, e]
  cases a; cases b; cases hp; cases hd; rfl

def comp (a : M.Ext N f) (b : N.Ext L g) (e : u ≫ v = w)
    {h : XHom w X Z} (eh : f.hom ≫ g.hom = h.hom) : M.Ext L h where
  p := a.p.comp b.p e
  d := a.d.comp b.d e
  inside := by
    rw [XHom.comp_hom,a.inside_assoc,b.inside,← eh,Category.assoc]
  boundary := by
    rw [XHom.comp_hom,XHom.comp_hom,a.boundary_assoc,b.boundary,Category.assoc]

end Ext

/-- Refinement arrow. -/
abbrev Ref (M' : X.CModel) := M.Ext M' (Hom.x (𝟙 X))

def refl : M.Ref M where
  p := Hom.x (𝟙 _)
  d := Hom.x (𝟙 _)
  inside := by simp
  boundary := by simp

variable {M} {N : Y.CModel} {f : XHom u X Y}

def Ext.pre {M' : X.CModel} (a : M.Ext N f) (b : M'.Ref M) : M'.Ext N f :=
  b.comp a (Category.id_comp _) (Category.id_comp _)

def Ext.post {N' : Y.CModel} (a : M.Ext N f) (b : N.Ref N') : M.Ext N' f :=
  a.comp b (Category.comp_id _) (Category.comp_id _)

/-- Thin models: uniqueness of extensions out of this source.
These are cofinal among models. -/
def Thin (M : X.CModel) : Prop :=
  ∀ ⦃T : Scheme.{0}⦄ ⦃Y : SFT T⦄ ⦃u : S ⟶ T⦄ ⦃f : XHom u X Y⦄
    ⦃N : Y.CModel⦄, ∀ (a b : M.Ext N f), a = b

lemma thin (M : X.CModel) [IsSchemeTheoreticallyDominant M.j.hom] : M.Thin := by
  intro T Y u f N a b
  exact Ext.ext (IsSchemeTheoreticallyDominant.ext N.P.π (by simp) M.j.hom
    (a.inside.trans b.inside.symm))

lemma ext_of_pb [IsReduced M.D.X] (p : XHom u M.P N.P)
    (h : IsPullback M.j.hom f.hom p.hom N.j.hom) :
    ∃ a : M.Ext N f, a.p = p := by
  have hr := range_cart_sq h
  rw [M.pair.range,N.pair.range,Set.preimage_compl,compl_inj_iff] at hr
  obtain ⟨d,e⟩ := IsClosedImmersion.exists_lift_of_reduced
      (M.b.hom ≫ p.hom) N.b.hom (by
        rintro _ ⟨x,rfl⟩; exact hr.le (Set.mem_range_self x))
  exact ⟨⟨p,⟨d,by rw [← N.b.over, ← Category.assoc,e]; simp⟩,h.w,e.symm⟩,rfl⟩

private lemma ext_of_interior [IsSchemeTheoreticallyDominant M.j.hom] [IsReduced M.D.X]
    (hf : f.Proper) (p : XHom u M.P N.P)
    (e : M.j.hom ≫ p.hom = f.hom ≫ N.j.hom) :
    Nonempty (M.Ext N f) := by
  have pb : IsPullback M.j.hom f.hom p.hom N.j.hom := by
    apply IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ e
    let l := pullback.lift _ _ e
    have : IsImmersion (l ≫ pullback.fst _ _) := by
      unfold l
      rw [pullback.lift_fst]; infer_instance
    have := IsImmersion.of_comp l (pullback.fst _ _)
    -- Proper by comparison over S
    let a := Y.cart u
    let q := a.pb.lift (pullback.snd p.hom N.j.hom)
      (pullback.fst _ _ ≫ M.P.π) (by
        rw [← N.j.over]
        rw [← Category.assoc, ← pullback.condition]
        simp)
    have : IsSeparated (q ≫ (Y.baseChange u).π) := by
      rw [a.pb.lift_snd]
      infer_instance
    have : IsSeparated q := .of_comp _ (Y.baseChange u).π
    have : l ≫ q = (f.lift a).hom := a.pb.hom_ext
      (by rw [Category.assoc, a.pb.lift_fst, pullback.lift_snd, XHom.lift_hom])
      (by rw [Category.assoc, a.pb.lift_snd, pullback.lift_fst_assoc, Hom.over, Hom.over])
    have : IsProper (l ≫ q) := this.symm ▸ hf.lift a
    have : IsProper l := .of_comp _ q
    exact ⟨⟨l.isEmbedding,l.isClosedMap.isClosed_range⟩⟩
  obtain ⟨a,_⟩ := ext_of_pb p pb
  exact ⟨a⟩

lemma exists_closure (a : X ⟶ X') [IsImmersion a.hom] [IsProper X'.π] :
    ∃ (M : X.CModel) (i : M.P ⟶ X'), M.j ≫ i = a ∧
      IsSchemeTheoreticallyDominant M.j.hom ∧ IsReduced M.D.X := by
  let P : SFT S := { X := _, π := a.hom.imageι ≫ X'.π, sft := {} }
  let i : P ⟶ X' := ⟨a.hom.imageι,rfl⟩
  let j : X ⟶ P := ⟨a.hom.toImage,by simp [P]⟩
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion a.hom.toImage)
  have : IsProper P.π := by dsimp [P]; infer_instance
  exact ⟨ofOpen j,i,Hom.ext a.hom.toImage_imageι,
    inferInstanceAs (IsSchemeTheoreticallyDominant a.hom.toImage),inferInstance⟩

lemma extend (M : X.CModel) (N : Y.CModel) (hf : f.Proper) :
    ∃ K : X.CModel, K.Thin ∧ IsReduced K.D.X ∧ Nonempty (K.Ref M) ∧ Nonempty (K.Ext N f) := by
  let P := N.P.baseChange u
  let c := N.P.cart u
  let g : X ⟶ P := (f.post N.j).lift c
  let a := SFT.pair M.j g
  have : IsImmersion (a.hom ≫ (fst _ _).hom) := by
    rw [← comp_hom,pair_fst]; infer_instance
  have := IsImmersion.of_comp a.hom (fst _ _).hom
  have : IsProper P.π := MorphismProperty.of_isPullback c.pb (inferInstance : IsProper N.P.π)
  have : IsProper (fst M.P P).hom :=
    MorphismProperty.of_isPullback (prod_pb _ _).flip inferInstance
  have : IsProper (M.P.prod P).π := by
    rw [← (fst _ _).over]; infer_instance
  obtain ⟨K,i,e,_,_⟩ := exists_closure a
  refine ⟨K,K.thin,inferInstance,ext_of_interior ?_ (Hom.x (i ≫ fst _ _)) ?_,
    ext_of_interior hf (c.x.pre (i ≫ snd _ _)) ?_⟩
  · exact (Cart.id X).x_proper
  · rw [Hom.x_hom,← comp_hom,← Category.assoc,e,pair_fst]
    simp
  · rw [XHom.pre_hom,← Category.assoc,← comp_hom,← Category.assoc,e,pair_snd]
    exact XHom.lift_hom _ c

lemma common (M M' : X.CModel) :
    ∃ K : X.CModel, K.Thin ∧ IsReduced K.D.X ∧ Nonempty (K.Ref M) ∧ Nonempty (K.Ref M') :=
  M.extend M' (Cart.id X).x_proper

end CModel

/-- Admits a compactification. -/
class Compactifiable (X : SFT S) : Prop where
  exists_model : Nonempty X.CModel

lemma CModel.compactifiable (M : X.CModel) : X.Compactifiable :=
  ⟨⟨M⟩⟩

lemma nonempty_cModel (X : SFT S) [X.Compactifiable] : Nonempty X.CModel :=
  Compactifiable.exists_model

lemma CModel.exists_ext [X.Compactifiable] {f : XHom u X Y} (N : Y.CModel)
    (hf : f.Proper) : ∃ M : X.CModel, Nonempty (M.Ext N f) := by
  obtain ⟨M⟩ := X.nonempty_cModel
  obtain ⟨K,_,_,_,e⟩ := M.extend N hf
  exact ⟨K,e⟩

/-- Model for a proper scheme. -/
@[implicit_reducible] def closedModel (X : SFT S) [IsProper X.π] : X.CModel :=
  have : IsOpenImmersion (Hom.hom <| 𝟙 X) := by rw [id_hom]; infer_instance
  CModel.ofOpen (𝟙 X)

lemma Compactifiable.of_proper (X : SFT S) [IsProper X.π] : X.Compactifiable :=
  X.closedModel.compactifiable

instance (S : Scheme.{0}) : Compactifiable (base S) :=
  have : IsProper (base S).π := inferInstanceAs (IsProper <| 𝟙 S)
  .of_proper _

instance (M : X.CModel) : M.P.Compactifiable := .of_proper _
instance (M : X.CModel) : M.D.Compactifiable := .of_proper _

lemma Compactifiable.of_immersion (j : X ⟶ X') [IsImmersion j.hom] [X'.Compactifiable] :
    X.Compactifiable := by
  obtain ⟨M⟩ := X'.nonempty_cModel
  have : IsImmersion (j ≫ M.j).hom := by rw [comp_hom]; infer_instance
  obtain ⟨K,-⟩ := CModel.exists_closure (j ≫ M.j)
  exact K.compactifiable

namespace CModel

variable (N : Y.CModel) (c : Cart u X Y)

def bc : X.CModel where
  P := N.P.baseChange u
  D := N.D.baseChange u
  b := (N.D.cart u).liftMap (N.P.cart u) N.b
  j := c.liftMap (N.P.cart u) N.j
  proper := MorphismProperty.of_isPullback (N.P.cart u).pb inferInstance
  pair := N.pair.of_cart (Cart.comm_liftMap ..) (Cart.comm_liftMap ..)

def bcExt : (N.bc c).Ext N c.x where
  p := (N.P.cart u).x
  d := (N.D.cart u).x
  boundary := ((N.D.cart u).comm_liftMap (N.P.cart u) N.b).eq
  inside := (c.comm_liftMap (N.P.cart u) N.j).eq

end CModel

lemma Cart.compactifiable (c : Cart u X Y) [Y.Compactifiable] : X.Compactifiable :=
  let ⟨N⟩ := Y.nonempty_cModel
  (N.bc c).compactifiable

instance (Y : SFT T) [Y.Compactifiable] (u : S ⟶ T) : (Y.baseChange u).Compactifiable :=
  (Y.cart _).compactifiable

namespace CModel

variable {M : X.CModel} {N : Y.CModel} {f : XHom u X Y}

lemma Ext.range (a : M.Ext N f) :
    Set.range M.j.hom = a.p.hom ⁻¹' Set.range N.j.hom := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, congr(($a.inside.symm) x)⟩
  · rw [M.pair.range,N.pair.range,Set.preimage_compl]
    apply compl_le_compl
    rintro _ ⟨x,rfl⟩
    exact ⟨_, congr(($a.boundary.symm) x)⟩

lemma Ext.range_b (a : M.Ext N f) :
    Set.range M.b.hom = a.p.hom ⁻¹' Set.range N.b.hom := by
  have h := a.range
  rw [M.pair.range,N.pair.range,Set.preimage_compl,compl_inj_iff] at h
  exact h

lemma Ext.pb (a : M.Ext N f) : IsPullback M.j.hom f.hom a.p.hom N.j.hom :=
  (IsOpenImmersion.isPullback _ _ _ _ a.inside
    (SetLike.coe_injective a.range.symm)).flip

/-- Enlarge the boundary, thus getting a model for an open subscheme. -/
structure Enlarge (M : X.CModel) (j : X' ⟶ X) where
  E : SFT S
  i : M.D ⟶ E
  b : E ⟶ M.P
  fac : i ≫ b = M.b
  inc : X' ⟶ M.P
  inc_eq : inc = j ≫ M.j
  pair : TruePair b inc

attribute [reassoc (attr := simp)] Enlarge.fac

namespace Enlarge

variable {j : X' ⟶ X} (k : M.Enlarge j)

instance : IsClosedImmersion k.b.hom := k.pair.closed

instance : IsClosedImmersion k.i.hom :=
  have : IsClosedImmersion (k.i.hom ≫ k.b.hom) := by
    rw [← comp_hom,k.fac]
    infer_instance
  .of_comp _ k.b.hom

abbrev model : X'.CModel := ⟨M.P,k.E,k.b,k.inc,k.pair⟩

def refl (M : X.CModel) : M.Enlarge (𝟙 X) :=
  ⟨M.D,𝟙 _,M.b,by simp,M.j,by simp,M.pair⟩

/-- Two-step enlargement. -/
def trans {X'' : SFT S} {j' : X'' ⟶ X'} (k' : k.model.Enlarge j') : M.Enlarge (j' ≫ j) :=
  ⟨k'.E,k.i ≫ k'.i,k'.b,by rw [Category.assoc,k'.fac]; exact k.fac,
    k'.inc,by rw [k'.inc_eq,Category.assoc,← k.inc_eq],
    k'.pair⟩

lemma exists_ext {j' : Y' ⟶ Y} (k' : N.Enlarge j') [IsReduced k.E.X]
    (a : M.Ext N f) {f' : XHom u X' Y'} (h : IsPullback j.hom f'.hom f.hom j'.hom) :
    ∃ b : k.model.Ext k'.model f', b.p = a.p := by
  have : IsReduced k.model.D.X := inferInstanceAs (IsReduced k.E.X)
  apply ext_of_pb
  change IsPullback k.inc.hom _ _ k'.inc.hom
  rw [k.inc_eq,k'.inc_eq]
  exact h.paste_horiz a.pb

lemma boundary_comm {j' : Y' ⟶ Y} (k' : N.Enlarge j')
    (a : M.Ext N f) {f' : XHom u X' Y'} (b : k.model.Ext k'.model f')
    (hp : b.p = a.p) :
    k.i.hom ≫ b.d.hom = a.d.hom ≫ k'.i.hom := by
  rw [← cancel_mono k'.model.b.hom,Category.assoc, ← b.boundary,hp]
  change _ ≫ k.b.hom ≫ _ = _ ≫ k'.b.hom
  rw [← Category.assoc, ← comp_hom,k.fac,a.boundary,Category.assoc,← comp_hom,k'.fac]

end Enlarge

lemma exists_enlarge (M : X.CModel) [IsReduced M.D.X]
    (j : X' ⟶ X) [IsOpenImmersion j.hom] :
    ∃ k : M.Enlarge j, IsReduced k.E.X := by
  have : IsOpenImmersion (j ≫ M.j).hom := by rw [comp_hom]; infer_instance
  let N := ofOpen (j ≫ M.j)
  have : Set.range M.b.hom ⊆ Set.range N.b.hom := by
    rw [← Set.compl_subset_compl, ← M.pair.range, ← N.pair.range]
    rintro _ ⟨x,rfl⟩
    exact ⟨j.hom x,rfl⟩
  obtain ⟨i,e⟩ := SFT.exists_lift_of_reduced M.b N.b this
  exact ⟨⟨N.D,i,N.b,e,N.j,rfl,N.pair⟩,inferInstanceAs (IsReduced N.D.X)⟩

end CModel
end AlgebraicGeometry.SFT
