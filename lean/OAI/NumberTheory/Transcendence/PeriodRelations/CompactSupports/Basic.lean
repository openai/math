module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Compactification
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Compact supports via models

For cochain complexes with appropriate excision.
Main `CompactSupports.H`, `CompactSupports.eval`, `CompactSupports.Tr.pull` for arrows proper relative
to base change, `CompactSupports.push` for open immersions. Operations are total;
their laws can require compactifiability.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations

universe l m n

/-- A compact supports context.
Contravariant cochains and excision for changes of compactification. -/
structure CompactSupports (S : Scheme.{0}) where
  abs : SFT S → Cx.{l}
  res {X Y} : (X ⟶ Y) → (abs Y ⟶ₖ abs X)
  res_id (X) : res (𝟙 X) = Cx.Hom.id _
  res_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ g) = (res f).comp (res g)
  empty (X) [IsEmpty X.X] : (abs X).Acyclic
  excise {X : SFT S} {M N : X.CModel} (a : M.Ref N) :
    Cx.IsCart (res N.b) (res a.p.ofId) (res a.d.ofId) (res M.b)

namespace CompactSupports
open AlgebraicGeometry.SFT

attribute [simp] res_id

variable {S T V : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ V} {w : S ⟶ V}
  {X X' X'' : SFT S} {Y Y' : SFT T} {Z Z' : SFT V}
  (F : CompactSupports.{l} S) {G : CompactSupports.{m} T} {J : CompactSupports.{n} V}

abbrev rel (a : X' ⟶ X) := Cx.fiber (F.res a)

/-- Transfer (contravariant) across contexts. -/
structure Tr (u : S ⟶ T) (F : CompactSupports.{l} S) (G : CompactSupports.{m} T) where
  res {X : _} {Y : _} : XHom u X Y → (G.abs Y ⟶ₖ F.abs X)
  square {X X' : _} {Y Y' : _} (f : XHom u X Y) (g : XHom u X' Y')
    {a : X' ⟶ X} {b : Y' ⟶ Y} (h : a.hom ≫ f.hom = g.hom ≫ b.hom) :
    (F.res a).comp (res f) = (res g).comp (G.res b)

def id : Tr (𝟙 S) F F where
  res f := F.res f.ofId
  square f g a b e := by
    rw [← res_comp,← res_comp]
    exact congrArg _ (SFT.Hom.ext e)

variable {F} (t : Tr u F G) (s : Tr v G J) (r : Tr w F J)

namespace Tr

/-- Composition law. -/
structure Seq : Prop where
  over : u ≫ v = w
  comp {X : _} {Y : _} {Z : _} (f : XHom u X Y) (g : XHom v Y Z) {h : XHom w X Z}
    (e : f.hom ≫ g.hom = h.hom) : (t.res f).comp (s.res g) = r.res h

lemma seq_pre : Seq F.id t t := by
  refine ⟨Category.id_comp _,?_⟩
  intro X Y Z f g h e
  simpa [CompactSupports.id] using t.square g h (a := f.ofId) (b := 𝟙 _) (by simpa using e)

lemma seq_post : Seq t G.id t := by
  refine ⟨Category.comp_id _,?_⟩
  intro X Y Z f g h e
  simpa [CompactSupports.id] using (t.square h f (a := 𝟙 _) (b := g.ofId) (by simpa using e.symm)).symm

variable {a : X' ⟶ X} {b : Y' ⟶ Y} {c : Z' ⟶ Z}

def relMap (f : XHom u X Y) (g : XHom u X' Y')
    (e : a.hom ≫ f.hom = g.hom ≫ b.hom) : G.rel b ⟶ₖ F.rel a :=
  Cx.fiber.map _ _ (t.square f g e)

variable {t s r}

lemma Seq.relMap_comp (h : Seq t s r)
    {f : XHom u X Y} {f' : XHom u X' Y'}
    {g : XHom v Y Z} {g' : XHom v Y' Z'}
    {k : XHom w X Z} {k' : XHom w X' Z'}
    {l : a.hom ≫ f.hom = f'.hom ≫ b.hom}
    {m : b.hom ≫ g.hom = g'.hom ≫ c.hom}
    {n : a.hom ≫ k.hom = k'.hom ≫ c.hom}
    (e : f.hom ≫ g.hom = k.hom) (e' : f'.hom ≫ g'.hom = k'.hom) :
    (t.relMap f f' l).comp (s.relMap g g' m) = r.relMap k k' n := by
  unfold relMap
  rw [Cx.fiber.map_comp]
  congr 1
  · exact h.comp f g e
  · exact h.comp f' g' e'

variable (t) {M : X.CModel} {N : Y.CModel} {L : Z.CModel}
  {f : XHom u X Y} {g : XHom v Y Z} {k : XHom w X Z}

/-- Pull at model level. -/
def level (a : M.Ext N f) : G.rel N.b ⟶ₖ F.rel M.b :=
  t.relMap a.p a.d a.boundary

lemma Seq.level_H {t : Tr u F G} (h : Seq t s r) (a : M.Ext N f) (b : N.Ext L g)
    (e : f.hom ≫ g.hom = k.hom) {i} (x : (J.rel L.b).H i) :
    (t.level a).H i ((s.level b).H i x) =
      (r.level (a.comp b h.over e)).H i x := by
  have : (t.level a).comp (s.level b) = r.level (a.comp b h.over e) :=
    h.relMap_comp rfl rfl
  rw [← this,Cx.Hom.comp_H,AddMonoidHom.comp_apply]

lemma level_pre_H {M' : X.CModel} (a : M.Ext N f) (b : M'.Ref M)
    {i} (x : (G.rel N.b).H i) :
    (F.id.level b).H i ((t.level a).H i x) = (t.level (a.pre b)).H i x :=
  t.seq_pre.level_H b a (Category.id_comp _) x

lemma level_post_H {N' : Y.CModel} (a : M.Ext N f) (b : N.Ref N')
    {i} (x : (G.rel N'.b).H i) :
    (t.level a).H i ((G.id.level b).H i x) = (t.level (a.post b)).H i x :=
  t.seq_post.level_H a b (Category.comp_id _) x

end Tr

variable (F)

lemma id_level_qiso {M N : X.CModel} (a : M.Ref N) : (F.id.level a).Qiso :=
  (F.excise a).qiso

/-! ## Compact support groups -/

private structure Solution (X : SFT S) (i : ℤ) where
  H : AddCommGrpCat.{l}
  eval (M : X.CModel) : H ≃+ (F.rel M.b).H i
  refines {M N : X.CModel} (a : M.Ref N) (x : H) :
    (F.id.level a).H i (eval N x) = eval M x

private lemma hasSolution (X : SFT S) (i : ℤ) : Nonempty (Solution F X i) := by
  by_cases h : Nonempty X.CModel
  swap
  · exact ⟨(F.abs X).H i, fun M => (h ⟨M⟩).elim, fun {M} => (h ⟨M⟩).elim⟩
  obtain ⟨L⟩ := h
  have ex (M : X.CModel) :
      ∃ (e : (F.rel L.b).H i ≃+ (F.rel M.b).H i) (K : X.CModel)
        (a : K.Ref M) (b : K.Ref L),
        ∀ x, (F.id.level a).H i (e x) = (F.id.level b).H i x := by
    obtain ⟨K,_,_,⟨a⟩,⟨b⟩⟩ := M.common L
    refine ⟨((F.id_level_qiso b).equiv i).trans ((F.id_level_qiso a).equiv i).symm,K,a,b,?_⟩
    intro x
    exact ((F.id_level_qiso a).equiv i).apply_symm_apply _
  choose e K a b w using ex
  refine ⟨_,e,?_⟩
  intro M N c x
  obtain ⟨R,hR,_,⟨iM⟩,⟨iN⟩⟩ := (K M).common (K N)
  apply (F.id_level_qiso ((a M).pre iM) i).1
  rw [F.id.level_pre_H c,
      hR (c.pre ((a M).pre iM)) ((a N).pre iN),
      ← F.id.level_pre_H (a N), ← F.id.level_pre_H (a M),
      w, w, F.id.level_pre_H (b N), F.id.level_pre_H (b M),
      hR ((b N).pre iN) ((b M).pre iM)]

/-- Compactly supported cohomology. Require compactifiability. -/
@[no_expose] def H (X : SFT S) (i : ℤ) : AddCommGrpCat.{l} :=
  (hasSolution F X i).some.H

/-- Model realization. -/
@[no_expose] def eval (M : X.CModel) (i : ℤ) : F.H X i ≃+ (F.rel M.b).H i :=
  (hasSolution F X i).some.eval M

lemma refines {M N : X.CModel} (a : M.Ref N) {i} (x : F.H X i) :
    (F.id.level a).H i (F.eval N i x) = F.eval M i x :=
  (hasSolution F X i).some.refines a x

/-! ## Proper pull -/

variable {F}

lemma _root_.AlgebraicGeometry.SFT.XHom.Proper.of_pb
    {f : XHom u X Y} {g : XHom u X' Y'} {i : X ⟶ X'} {j : Y ⟶ Y'}
    (hg : g.Proper) (h : IsPullback i.hom f.hom g.hom j.hom) :
    f.Proper := by
  let c := Y.cart u
  let d := Y'.cart u
  have s : IsPullback i.hom (f.lift c).hom (g.lift d).hom (c.liftMap d j).hom := by
    apply IsPullback.of_bot _ _ (c.comm_liftMap d j).pb.flip
    · simpa
    exact d.pb.hom_ext (by simpa using h.w) (by simp)
  exact MorphismProperty.of_isPullback s (hg.lift _)

namespace Tr

variable {M M' : X.CModel} {N N' : Y.CModel} {f : XHom u X Y} {i : ℤ}

private def descend (a : M.Ext N f) : G.H Y i →+ F.H X i :=
  (F.eval M i).symm.toAddMonoidHom.comp
    (((t.level a).H i).comp (G.eval N i).toAddMonoidHom)

private lemma eval_descend (a : M.Ext N f) (x : G.H Y i) :
    F.eval M i (t.descend a x) = (t.level a).H i (G.eval N i x) :=
  (F.eval M i).apply_symm_apply _

private lemma descend_same (a : M.Ext N f) (b : M'.Ext N f) (x : G.H Y i) :
    t.descend a x = t.descend b x := by
  obtain ⟨K,h,_,⟨p⟩,⟨q⟩⟩ := M.common M'
  apply (F.eval K i).injective
  rw [← F.refines p, ← F.refines q (t.descend b x),
      eval_descend,eval_descend,level_pre_H,level_pre_H,h (a.pre p) (b.pre q)]

private lemma descend_ref (a : M.Ext N f) (b : M'.Ext N' f) (p : N.Ref N') (x : G.H Y i) :
    t.descend a x = t.descend b x := by
  rw [← t.descend_same (a.post p) b x]
  apply (F.eval M i).injective
  rw [eval_descend,eval_descend,← t.level_post_H,G.refines]

private lemma descend_unique (a : M.Ext N f) (b : M'.Ext N' f) (x : G.H Y i) :
    t.descend a x = t.descend b x := by
  have := M.compactifiable
  have hf := XHom.Proper.of_pb a.p.proper_of_proper a.pb
  obtain ⟨L,_,_,⟨p⟩,⟨q⟩⟩ := N.common N'
  obtain ⟨K,⟨c⟩⟩ := L.exists_ext hf
  rw [← t.descend_ref c a p, ← t.descend_ref c b q]

end Tr

/-- Totalization helper. -/
def orZero {A : Type*} [Zero A] (p : A → Prop) : A :=
  open Classical in if h : ∃ x, p x then h.choose else 0

lemma orZero_eq {A : Type*} [Zero A] {p : A → Prop} {x : A} (h : p x)
    (u : ∀ y, p y → y = x) : orZero p = x := by
  have e : ∃ y, p y := ⟨_,h⟩
  rw [orZero,dite_eq_left e]; exact u _ e.choose_spec

lemma orZero_spec {A : Type*} [Zero A] {p : A → Prop} (h : ∃ x, p x) :
    p (orZero p) := by
  simpa only [orZero,dite_eq_left h] using h.choose_spec

namespace Tr

/-- Proper pull (including base change, coefficient changes, comparison, …). -/
@[no_expose] def pull (f : XHom u X Y) (i : ℤ) : G.H Y i →+ F.H X i :=
  orZero fun h => ∃ (M : X.CModel) (N : Y.CModel) (a : M.Ext N f), h = t.descend a

lemma eval_pull {i : ℤ} {f : XHom u X Y}
    {M : X.CModel} {N : Y.CModel} (a : M.Ext N f) (x : G.H Y i) :
    F.eval M i (t.pull f i x) = (t.level a).H i (G.eval N i x) := by
  have : t.pull f i = t.descend a := by
    refine orZero_eq ⟨M,N,a,rfl⟩ ?_
    rintro _ ⟨_,_,b,rfl⟩
    exact AddMonoidHom.ext (t.descend_unique b a)
  rw [this,eval_descend]

variable {t s r}

/-- Sequential transfers compose, for maps relatively proper. -/
lemma Seq.pull [X.Compactifiable] [Y.Compactifiable] [Z.Compactifiable]
    (h : Seq t s r) {f : XHom u X Y} {g : XHom v Y Z} {k : XHom w X Z}
    (hf : f.Proper) (hg : g.Proper) (e : f.hom ≫ g.hom = k.hom)
    {i} (x : J.H Z i) :
    t.pull f i (s.pull g i x) = r.pull k i x := by
  obtain ⟨L⟩ := Z.nonempty_cModel
  obtain ⟨N,⟨b⟩⟩ := L.exists_ext hg
  obtain ⟨M,⟨a⟩⟩ := N.exists_ext hf
  apply (F.eval M i).injective
  rw [t.eval_pull a,s.eval_pull b,h.level_H a b e,← r.eval_pull]

end Tr

variable (F)

/-- Within-context proper pull. -/
def pull (f : X ⟶ X') (i : ℤ) : F.H X' i →+ F.H X i :=
  F.id.pull f.x i

variable {i : ℤ}

@[simp] lemma pull_id [X.Compactifiable] (x : F.H X i) :
    F.pull (𝟙 X) i x = x := by
  obtain ⟨M⟩ := X.nonempty_cModel
  apply (F.eval M i).injective
  rw [pull,F.id.eval_pull M.refl,F.refines]

lemma pull_comp [X.Compactifiable] [X'.Compactifiable] [X''.Compactifiable]
    (f : X ⟶ X') (g : X' ⟶ X'') [IsProper f.hom] [IsProper g.hom]
    (x : F.H X'' i) :
    F.pull (f ≫ g) i x = F.pull f i (F.pull g i x) :=
  (F.id.seq_pre.pull f.x_proper g.x_proper (k := Hom.x _) rfl x).symm

variable {F}

lemma Tr.square_pull [X.Compactifiable] [X'.Compactifiable]
    [Y.Compactifiable] [Y'.Compactifiable]
    {f : XHom u X Y} {g : XHom u X' Y'} (hf : f.Proper) (hg : g.Proper)
    {a : X' ⟶ X} {b : Y' ⟶ Y} [IsProper a.hom] [IsProper b.hom]
    (h : a.hom ≫ f.hom = g.hom ≫ b.hom)
    (x : G.H Y i) :
    F.pull a i (t.pull f i x) = t.pull g i (G.pull b i x) :=
  (t.seq_pre.pull a.x_proper hf (k := g.post b) h x).trans
    (t.seq_post.pull hg b.x_proper rfl x).symm

/-! ## Open push -/

variable (F)

variable {M : X.CModel} {j : X' ⟶ X}

/-- Push from a bigger boundary. -/
def raise (k : M.Enlarge j) : F.rel k.b ⟶ₖ F.rel M.b :=
  Cx.fiber.map (.id _) (F.res k.i) (by rw [← res_comp,k.fac]; simp)

private def extendAux (k : M.Enlarge j) : F.H X' i →+ F.H X i :=
  (F.eval M i).symm.toAddMonoidHom.comp
    (((F.raise k).H i).comp (F.eval k.model i).toAddMonoidHom)

private lemma eval_extendAux (k : M.Enlarge j) (x : F.H X' i) :
    F.eval M i (F.extendAux k x) = (F.raise k).H i (F.eval k.model i x) :=
  (F.eval M i).apply_symm_apply _

variable {F} {N : Y.CModel} {j' : Y' ⟶ Y} {f : XHom u X Y} {g : XHom u X' Y'}

lemma Tr.raise_sq (a : M.Ext N f) (k : M.Enlarge j) (l : N.Enlarge j')
    (b : k.model.Ext l.model g) (hp : b.p = a.p) :
    (t.level a).comp (G.raise l) = (F.raise k).comp (t.level b) := by
  unfold level relMap raise
  rw [Cx.fiber.map_comp,Cx.fiber.map_comp]
  congr 1
  · simpa using congrArg t.res hp.symm
  · exact (t.square _ _ (k.boundary_comm l a b hp)).symm

private lemma Tr.pull_extendAux (a : M.Ext N f) (k : M.Enlarge j) (l : N.Enlarge j')
    [IsReduced k.E.X] (h : IsPullback j.hom g.hom f.hom j'.hom)
    (x : G.H Y' i) :
    t.pull f i (G.extendAux l x) = F.extendAux k (t.pull g i x) := by
  obtain ⟨b,hp⟩ := k.exists_ext l a h
  apply (F.eval M i).injective
  rw [t.eval_pull a,eval_extendAux,eval_extendAux,t.eval_pull b,
      ← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply ((F.raise k).H i),
      ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,t.raise_sq a k l b hp]

variable (F)

private lemma extendAux_ref {L : X.CModel} (a : M.Ref L) (k : M.Enlarge j)
    (l : L.Enlarge j) [IsReduced k.E.X] (x : F.H X' i) :
    F.extendAux l x = F.extendAux k x := by
  have := M.compactifiable
  have := k.model.compactifiable
  have h : F.pull (𝟙 X) i (F.extendAux l x) = F.extendAux k (F.pull (𝟙 X') i x) :=
    F.id.pull_extendAux a k l (.id_vert _) x
  simpa using h

/-- Push along open immersion. -/
@[no_expose] def push (j : X' ⟶ X) (i : ℤ) : F.H X' i →+ F.H X i :=
  orZero fun h => ∃ (M : X.CModel) (k : M.Enlarge j), h = F.extendAux k

private lemma push_eq (k : M.Enlarge j) : F.push j i = F.extendAux k := by
  refine orZero_eq ⟨M,k,rfl⟩ ?_
  rintro _ ⟨N,l,rfl⟩
  obtain ⟨K,_,_,⟨a⟩,⟨b⟩⟩ := M.common N
  have : IsOpenImmersion (j.hom ≫ M.j.hom) := by
    rw [← comp_hom, ← k.inc_eq]; exact k.pair.openImm
  have := IsOpenImmersion.of_comp j.hom M.j.hom
  obtain ⟨p,_⟩ := K.exists_enlarge j
  exact AddMonoidHom.ext fun x =>
    (F.extendAux_ref b p l x).trans (F.extendAux_ref a p k x).symm

lemma eval_push (k : M.Enlarge j) (x : F.H X' i) :
    F.eval M i (F.push j i x) = (F.raise k).H i (F.eval k.model i x) := by
  rw [F.push_eq k,eval_extendAux]

lemma _root_.AlgebraicGeometry.SFT.exists_reduced_cModel (X : SFT S) [X.Compactifiable] :
    ∃ M : X.CModel, IsReduced M.D.X := by
  obtain ⟨M⟩ := X.nonempty_cModel
  obtain ⟨K,_,h,_⟩ := M.common M
  exact ⟨K,h⟩

attribute [local implicit_reducible] CModel.Enlarge.refl CModel.Enlarge.trans

@[simp] lemma push_id [X.Compactifiable] (x : F.H X i) :
    F.push (𝟙 _) i x = x := by
  obtain ⟨M⟩ := X.nonempty_cModel
  let k := CModel.Enlarge.refl M
  have : F.raise k = Cx.Hom.id _ := by
    unfold raise
    have : F.res k.i = Cx.Hom.id _ := F.res_id _
    simp [this]
  apply (F.eval M i).injective
  rw [F.eval_push k,this]
  rw [Cx.Hom.id_H]; rfl

lemma push_comp [X.Compactifiable] (j' : X'' ⟶ X') (j : X' ⟶ X)
    [IsOpenImmersion j.hom] [IsOpenImmersion j'.hom] (x : F.H X'' i) :
    F.push (j' ≫ j) i x = F.push j i (F.push j' i x) := by
  obtain ⟨M,_⟩ := X.exists_reduced_cModel
  obtain ⟨k,h⟩ := M.exists_enlarge j
  have : IsReduced k.model.D.X := h
  obtain ⟨l,_⟩ := k.model.exists_enlarge j'
  have : (F.raise k).comp (F.raise l) = F.raise (k.trans l) := by
    unfold raise
    rw [Cx.fiber.map_comp]
    congr 1
    exact (F.res_comp k.i l.i).symm
  apply (F.eval M i).injective
  rw [F.eval_push (k.trans l),F.eval_push k,F.eval_push l,← this,Cx.Hom.comp_H]
  rfl

variable {F}

/-- Proper-open interchange. -/
lemma Tr.pull_push [X.Compactifiable] [Y.Compactifiable] [IsOpenImmersion j'.hom]
    (hf : f.Proper) (sq : IsPullback j.hom g.hom f.hom j'.hom)
    (x : G.H Y' i) :
    t.pull f i (G.push j' i x) = F.push j i (t.pull g i x) := by
  have : IsOpenImmersion j.hom := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨M⟩ := X.nonempty_cModel
  obtain ⟨N,_⟩ := Y.exists_reduced_cModel
  obtain ⟨L,_,_,_,⟨a⟩⟩ := M.extend N hf
  obtain ⟨k,_⟩ := L.exists_enlarge j
  obtain ⟨l,_⟩ := N.exists_enlarge j'
  rw [F.push_eq k,G.push_eq l]
  exact t.pull_extendAux a k l sq x

variable (F)

lemma pull_push {U U' : SFT S} [X.Compactifiable] [U.Compactifiable]
    {j' : U' ⟶ U} [IsOpenImmersion j'.hom] {f : X ⟶ U} [IsProper f.hom] {g : X' ⟶ U'}
    (sq : IsPullback j.hom g.hom f.hom j'.hom) (x : F.H U' i) :
    F.pull f i (F.push j' i x) = F.push j i (F.pull g i x) :=
  F.id.pull_push (j := j) (g := g.x) (j' := j') f.x_proper sq x

lemma pull_push_self [X.Compactifiable]
    (j : X' ⟶ X) [IsOpenImmersion j.hom] [IsProper j.hom] (x : F.H X' i) :
    F.pull j i (F.push j i x) = x := by
  have := Compactifiable.of_immersion j
  rw [F.pull_push (j := 𝟙 _) (g := 𝟙 _) _, F.pull_id,F.push_id]
  simp only [id_hom]
  exact .of_horiz_isIso_mono ⟨rfl⟩

/-! ## Forget -/

private def modelForget (M : X.CModel) : F.rel M.b ⟶ₖ F.abs X :=
  (F.res M.j).comp (Cx.fiber.π _)

variable {F}

private lemma Tr.level_forget (a : M.Ext N f) :
    (F.modelForget M).comp (t.level a) = (t.res f).comp (G.modelForget N) := by
  unfold modelForget level relMap
  rw [Cx.Hom.comp_assoc,Cx.fiber.π_map,
      ← Cx.Hom.comp_assoc,t.square a.p f a.inside,Cx.Hom.comp_assoc]

variable (F)

/-- From compact supports to ordinary. -/
@[no_expose] def forget (X : SFT S) (i : ℤ) : F.H X i →+ (F.abs X).H i :=
  orZero fun h => ∃ M : X.CModel, h = ((F.modelForget M).H i).comp
    (F.eval M i).toAddMonoidHom

lemma forget_eq (M : X.CModel) (x : F.H X i) :
    F.forget X i x = (F.res M.j).H i ((Cx.fiber.π _).H i (F.eval M i x)) := by
  suffices e : F.forget X i = ((F.modelForget M).H i).comp (F.eval M i).toAddMonoidHom by
    rw [e,modelForget,Cx.Hom.comp_H]; rfl
  have h {K N : X.CModel} (a : K.Ref N) (y : F.H X i) :
      (F.modelForget K).H i (F.eval K i y) = (F.modelForget N).H i (F.eval N i y) := by
    rw [← F.refines a, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,F.id.level_forget a]
    have : F.id.res (Hom.x (𝟙 X)) = _ := F.res_id _
    rw [this]; simp
  refine orZero_eq ⟨M,rfl⟩ ?_
  rintro _ ⟨N,rfl⟩
  obtain ⟨K,_,_,⟨a⟩,⟨b⟩⟩ := M.common N
  exact AddMonoidHom.ext fun y => (h b y).symm.trans (h a y)

private lemma forget_eq' (M : X.CModel) (x : F.H X i) :
    F.forget X i x = (F.modelForget M).H i (F.eval M i x) := by
  rw [F.forget_eq M,modelForget,Cx.Hom.comp_H]; rfl

variable {F}

lemma Tr.forget_pull [X.Compactifiable] [Y.Compactifiable]
    (hf : f.Proper) (x : G.H Y i) :
    F.forget X i (t.pull f i x) = (t.res f).H i (G.forget Y i x) := by
  obtain ⟨N⟩ := Y.nonempty_cModel
  obtain ⟨M,⟨a⟩⟩ := N.exists_ext hf
  rw [F.forget_eq' M,G.forget_eq' N,t.eval_pull a,
      ← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,t.level_forget a,Cx.Hom.comp_H]; rfl

variable (F)

lemma forget_pull [X.Compactifiable] [X'.Compactifiable]
    (a : X ⟶ X') [IsProper a.hom] (x : F.H X' i) :
    F.forget X i (F.pull a i x) = (F.res a).H i (F.forget X' i x) :=
  F.id.forget_pull a.x_proper x

lemma bijective_forget (X : SFT S) [IsProper X.π] (i) :
    Function.Bijective (F.forget X i) := by
  let M := X.closedModel
  have : IsEmpty M.D.X := ⟨fun d => by
    have h : M.b.hom d ∈ Set.range M.j.hom := ⟨_,rfl⟩
    rw [M.pair.range] at h
    exact h (Set.mem_range_self d)⟩
  have hi : (F.modelForget M).Qiso := by
    apply Cx.Hom.Qiso.comp
    · change (F.res (𝟙 X)).Qiso
      rw [res_id]
      exact Cx.Hom.qiso_id
    · exact (Cx.fiber.les _).bijective_f_iff.mpr (F.empty M.D)
  have e : (F.forget X i : _ → _) = (F.modelForget M).H i ∘ F.eval M i :=
    funext (F.forget_eq' M)
  rw [e]
  exact (hi i).comp (F.eval M i).bijective

end CompactSupports
end OAI.NumberTheory.Transcendence.PeriodRelations
