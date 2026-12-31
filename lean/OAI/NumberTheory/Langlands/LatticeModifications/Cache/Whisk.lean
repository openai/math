module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.DG.PostWhisk

/-!
# Whiskering enhanced rows

Strict identities keep enhanced whiskering chains short.
`Nick.Square` for arrows in `DGCat` needs no choice of enhancements:
see `Nick.square_mk`. It composes, inverts (both legs invertible),
and evaluates and amplifies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open CategoryTheory DG

lemma Row.extCash {M C : Type} [SmallCategory C] {a b : Row M C}
    (s : a.src = b.src) (t : a.tgt = b.tgt)
    (h : ∀ m, Aligned (a.cash m) (b.cash m)) : a = b := by
  cases a
  cases b
  cases s
  cases t
  exact congrArg _ (funext fun m => (h m).eq)

namespace Nick

variable {M : Type} {X Y Z W X' Y' X'' Y'' : DGCat.{0}}
variable (a : Nick M X Y)

attribute [local irreducible] DGCat.instCategoryObj

section
attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.post preMap postMap post2

lemma pre_eta : a.pre X.eta = a :=
  Row.extCash a.src.comp_eta a.tgt.comp_eta fun m => preMap_eta (a.cash m)

lemma post_eta : a.post Y.eta = a :=
  Row.extCash a.src.eta_comp a.tgt.eta_comp fun m => postMap_eta (a.cash m)

lemma pre_comp (f : Enh Z X) (g : Enh W Z) :
    a.pre (f.comp g) = (a.pre f).pre g :=
  Row.extCash (.symm (a.src.comp_assoc f g)) (.symm (a.tgt.comp_assoc f g))
    fun m => preMap_preMap g f (a.cash m)

lemma post_comp (f : Enh Y Z) (g : Enh Z W) :
    a.post (g.comp f) = (a.post f).post g :=
  Row.extCash (g.comp_assoc f a.src) (g.comp_assoc f a.tgt)
    fun m => postMap_postMap g f (a.cash m)

lemma pre_post (f : Enh Z X) (g : Enh Y W) :
    (a.post g).pre f = (a.pre f).post g :=
  Row.extCash (g.comp_assoc a.src f) (g.comp_assoc a.tgt f)
    fun m => preMap_postMap g f (a.cash m)

lemma amplify_pre (K : Shape) (f : Enh Z X) :
    (a.pre f).amplify K = (a.amplify K).pre (f.post K) :=
  Row.extCash (a.src.comp_post f K) (a.tgt.comp_post f K)
    fun m => post2_preMap K (a.cash m) f

lemma amplify_post (K : Shape) (f : Enh Y Z) :
    (a.post f).amplify K = (a.amplify K).post (f.post K) :=
  Row.extCash (f.comp_post a.src K) (f.comp_post a.tgt K)
    fun m => post2_postMap K f (a.cash m)

end

lemma eval_pre (f : Enh Z X) (z : Z.Obj) :
    (a.pre f).eval z = a.eval (f.ob z) :=
  Row.extCash rfl rfl fun m => Aligned.of_eq (atV_preMap f (a.cash m) z)

lemma eval_post (f : Enh Y Z) (x : X.Obj) :
    (a.post f).eval x = (a.eval x).map f.h :=
  Row.extCash rfl rfl fun m => Aligned.of_eq (atV_postMap f (a.cash m) x)


lemma pre_eq (f : Enh Z X) : a.pre f = a.map (f.pre Y).h := rfl
lemma post_eq (f : Enh Y Z) : a.post f = a.map (f.post _).h := rfl
lemma eval_eq (x : X.Obj) : a.eval x = a.map (vert Y x).h := rfl
lemma amplify_eq (K : Shape) : a.amplify K = a.map (postFunctor K X Y).h := rfl

variable {a} {b : Nick M X Y}

def preIso (e : a ≅ b) (f : Enh Z X) : a.pre f ≅ b.pre f :=
  Row.mapIso e (f.pre Y).h

def postIso (e : a ≅ b) (f : Enh Y Z) : a.post f ≅ b.post f :=
  Row.mapIso e (f.post _).h

def evalIso (e : a ≅ b) (x : X.Obj) : a.eval x ≅ b.eval x :=
  Row.mapIso e (vert Y x).h

def amplifyIso (e : a ≅ b) (K : Shape) : a.amplify K ≅ b.amplify K :=
  Row.mapIso e (postFunctor K X Y).h


def evalMap (a : Nick M X Y) {x x' : X.Obj} (f : x ⟶ x') : a.eval x ⟶ a.eval x' where
  src := a.src.h.map f
  tgt := a.tgt.h.map f
  comm m := ((natH (a.cash m)).naturality f).symm

def plays (a : Nick M X Y) : X.Obj ⥤ Row M Y.Obj where
  obj := a.eval
  map := a.evalMap
  map_id x := Row.hom_ext _ _ (a.src.h.map_id x) (a.tgt.h.map_id x)
  map_comp f g := Row.hom_ext _ _ (a.src.h.map_comp f g) (a.tgt.h.map_comp f g)

attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.post preMap postMap post2

variable (a)

def preChange {f g : Enh Z X} (e : f ≅ g) : a.pre f ≅ a.pre g :=
  Row.isoMk (asIso (postMap a.src e.hom)) (asIso (postMap a.tgt e.hom)) fun m =>
    (post_pre_comm (a.cash m) e.hom).symm

def postChange {f g : Enh Y Z} (e : f ≅ g) : a.post f ≅ a.post g :=
  Row.isoMk (asIso (preMap a.src e.hom)) (asIso (preMap a.tgt e.hom)) fun m =>
    post_pre_comm e.hom (a.cash m)


attribute [local irreducible] pre post eval amplify

def preComp (f : Z ⟶ X) (g : W ⟶ Z) :
    a.pre (g ≫ f).rep ≅ (a.pre f.rep).pre g.rep :=
  a.preChange (DMap.repComp _ _) ≪≫ eqToIso (a.pre_comp ..)

def postComp (f : Y ⟶ Z) (g : Z ⟶ W) :
    a.post (f ≫ g).rep ≅ (a.post f.rep).post g.rep :=
  a.postChange (DMap.repComp _ _) ≪≫ eqToIso (a.post_comp ..)

def preId : a.pre (DMap.rep (𝟙 X)) ≅ a :=
  a.preChange (DMap.repId _) ≪≫ eqToIso a.pre_eta

def postId : a.post (DMap.rep (𝟙 Y)) ≅ a :=
  a.postChange (DMap.repId _) ≪≫ eqToIso a.post_eta

variable {a} {b : Nick M X' Y'} {c : Nick M X'' Y''}
variable {f : X ⟶ X'} {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}

lemma square_mk (f₀ : Enh X X') (g₀ : Enh Y Y') :
    a.Square b (.mk f₀) (.mk g₀) ↔ Nonempty (a.post g₀ ≅ b.pre f₀) :=
  ⟨Nonempty.map fun i => (a.postChange (DMap.mkRepIso _)).symm ≪≫ i ≪≫
      b.preChange (DMap.mkRepIso _),
    Nonempty.map fun i => a.postChange (DMap.mkRepIso _) ≪≫ i ≪≫
      (b.preChange (DMap.mkRepIso _)).symm⟩


lemma square_id {d : Nick M X Y} :
    a.Square d (𝟙 X) (𝟙 Y) ↔ Nonempty (a ≅ d) :=
  ⟨Nonempty.map fun i => a.postId.symm ≪≫ i ≪≫ d.preId,
    Nonempty.map fun i => a.postId ≪≫ i ≪≫ d.preId.symm⟩

lemma Square.comp (h : a.Square b f g) (k : b.Square c f' g') :
    a.Square c (f ≫ f') (g ≫ g') := by
  obtain ⟨e⟩ := h
  obtain ⟨j⟩ := k
  exact ⟨a.postComp .. ≪≫ postIso e _ ≪≫ (eqToIso (b.pre_post ..)).symm ≪≫
    preIso j _ ≪≫ (c.preComp ..).symm⟩

lemma Square.symm (h : a.Square b f g) [IsIso f] [IsIso g] :
    b.Square a (inv f) (inv g) := by
  let e : a.post g.rep ≅ b.pre f.rep := h.some
  have left : b ≅ (a.post g.rep).pre (DMap.rep (inv f)) :=
    b.preId.symm ≪≫ (eqToIso (congr_arg (fun t => b.pre (DMap.rep t)) (IsIso.inv_hom_id f))).symm ≪≫
      b.preComp .. ≪≫ preIso e.symm _
  have right : (a.post g.rep).post (DMap.rep (inv g)) ≅ a :=
    (a.postComp ..).symm ≪≫ eqToIso (congr_arg (fun t => a.post (DMap.rep t)) (IsIso.hom_inv_id g)) ≪≫
      a.postId
  exact ⟨postIso left _ ≪≫ (eqToIso (pre_post ..)).symm ≪≫ preIso right _⟩


lemma Square.eval (h : a.Square b f g) (x : X.Obj) :
    Nonempty ((a.eval x).map g.h ≅ b.eval (f.obj x)) :=
  ⟨(eqToIso (a.eval_post ..)).symm ≪≫ evalIso h.some x ≪≫ eqToIso (b.eval_pre ..)⟩

lemma Square.amplify (h : a.Square b f g) (K : Shape) :
    (a.amplify K).Square (b.amplify K) (f.diag K) (g.diag K) := by
  rw [← f.mk_rep, ← g.mk_rep, DMap.diag_mk, DMap.diag_mk, square_mk,
    ← amplify_post, ← amplify_pre]
  exact ⟨amplifyIso h.some _⟩

end Nick

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
