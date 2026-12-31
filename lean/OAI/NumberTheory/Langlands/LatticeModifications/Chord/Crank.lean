module

public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.Pre
public import OAI.NumberTheory.Langlands.DG.PostWhisk

/-!
# Whiskering a graph family to get two enhanced functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open CategoryTheory DG Graph Rep

variable {C D : DGCat.{0}} {G : Graph}

namespace Crank

/-- Given a graph family of enhanced functors, transpose to an enhanced
functor into graph diagrams. -/
def turn (g : G.Rep (Enh C D)) : Enh C (G.shape ⤇ D) :=
  (swapDiag _ _ _).obj g.diag

variable (g : G.Rep (Enh C D))

theorem turn_edge {a b} (e : G.edge a b) (X) :
    ((turn g).ob X).sketch.map e = atV (g.map e) X := by
  let F := vert D (K := C.bar) X
  have p : (turn g).ob X = (F.post G.shape).obj g.diag :=
    congrArg (fun t => t.obj g.diag) (vert_swap G.shape C.bar D X)
  apply Aligned.eq
  have k {u v : Diag G.shape D} (q : u = v) :
      Aligned (u.sketch.map e) (v.sketch.map e) := by subst v; exact .refl
  refine (k p).trans (.of_eq ?_)
  refine (F.post_arm g.diag _).trans ?_
  exact congrArg F.h.map (G.ofArms_arm _ _ _)

theorem turn_map {X Y} (f : X ⟶ Y) (a) :
    atV ((turn g).h.map f) a = (g.obj a).h.map f := by
  let V := vert D (K := G.shape) a
  have k : (V.post C.bar).obj (turn g) = g.obj a :=
    congrArg (fun t => t.obj g.diag) (post_vert_swap G.shape C.bar D a)
  exact (V.post_h_map (turn g) f).symm.trans ((Aligned.enh k f).eq)

variable (A : G.Rep (Enh C D)) {B : DGCat.{0}}

/-- Actor after the variable. -/
def drive (B : DGCat.{0}) : G.Rep (Enh (B ⇉ C) (B ⇉ D)) where
  obj a := (A.obj a).post B.bar
  map e := post2 B.bar (A.map e)

def L (B : DGCat.{0}) := turn (drive A B)

/-- Actor before the variable. -/
def load (B : DGCat.{0}) : G.Rep (Enh (D ⇉ B) (C ⇉ B)) where
  obj a := ((A.obj a).pre B).enh
  map e := pre2 B (A.map e)

def R (B : DGCat.{0}) := turn (load A B)

abbrev air (C D : DGCat.{0}) (G : Graph) := G.sketch _ ⋙ postF (underlying C D)

abbrev shadow := A.post (underlying C D)

private def precomp (F : Enh B C) (H : Enh C D) :
    (H.comp F).h ≅ F.h ⋙ H.h :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
    (Category.comp_id _).trans ((H.comp_h_map _ f).trans (Category.id_comp _).symm))

abbrev low (B : DGCat.{0}) :=
  underlying B C ⋙ Functor.whiskeringLeft _ _ _ ⋙ (shadow A).postMap

abbrev high (B : DGCat.{0}) :=
  underlying D B ⋙ Functor.whiskeringRight _ _ _ ⋙ (shadow A).postMap

private theorem turned {U : Type*} [Category* U] (R : D.Obj ⥤ U)
    (F : C.Obj ⥤ G.Rep U)
    (i : ∀ X a, R.obj ((g.obj a).ob X) ≅ (F.obj X).obj a)
    (edge : ∀ X {a b} (e : G.edge a b),
      R.map (atV (g.map e) X) ≫ (i X b).hom = (i X a).hom ≫ (F.obj X).map e)
    (nat : ∀ {X Y} (f : X ⟶ Y) a,
      R.map ((g.obj a).h.map f) ≫ (i Y a).hom = (i X a).hom ≫ (F.map f).app a) :
    Nonempty ((turn g).h ⋙ G.sketch _ ⋙ postF R ≅ F) := by
  refine ⟨NatIso.ofComponents (fun X => isoMk (i X) ?_) ?_⟩
  · intro a b e
    change R.map (((turn g).ob X).sketch.map e) ≫ _ = _
    rw [turn_edge]
    exact edge X e
  · intro X Y f
    ext a
    change R.map (atV ((turn g).h.map f) a) ≫ _ = _
    rw [turn_map]
    exact nat f a

private theorem step {a b : D.Obj} {f g : a ⟶ b} (p : f = g) :
    f ≫ 𝟙 _ = 𝟙 _ ≫ g := by simp [p]

theorem left : Nonempty ((L A B).h ⋙ air B D G ≅ low A B) := by
  refine turned (drive A B) (underlying B D) (low A B)
    (fun F a => precomp F (A.obj a)) ?_ ?_
  · intro F a b e
    ext X
    exact step ((congrArg (fun u => atV u X) (atV_post2 (A.map e) F)).trans (atV_preMap ..))
  · intro F H f a
    ext X
    exact step (atV_post_enh (A.obj a) f X)

-- Rewriting rather than reducing to keep defeq cost down
private lemma rep_map (o : G.Obj → C.Obj) (m : ∀ {a b}, G.edge a b → (o a ⟶ o b))
    {a b} (e : G.edge a b) : (Graph.Rep.mk o m).map e = m e := rfl

theorem right : Nonempty ((R A B).h ⋙ air C B G ≅ high A B) := by
  refine turned (load A B) (underlying C B) (high A B)
    (fun F a => precomp (A.obj a) F) ?_ ?_
  · intro F a b e
    ext X
    have p : atV ((load A B).map e) F = postMap F (A.map e) := by
      unfold load
      rw [rep_map]
      exact atV_pre2 (A.map e) F
    exact step ((congrArg (fun u => atV u X) p).trans (atV_postMap F (A.map e) X))
  · intro F H f a
    ext X
    exact step ((congrArg (fun u => atV u X) (((A.obj a).pre B).enh_h_map f)).trans
      (atV_pre (A.obj a) f X))

end Crank
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
