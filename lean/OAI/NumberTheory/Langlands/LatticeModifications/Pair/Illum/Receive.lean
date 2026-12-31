module
public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.BUP.Gather
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flip.FlipBook
import OAI.NumberTheory.Langlands.ULPlan.Map
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Receiving viewers along bounded ultraproduct -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {A : I → Ac.{0}} [∀ i, Abel (A i)] [∀ i, Measured (A i)]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)
variable {D : I → DGCat.{0}} [∀ i, Stable (D i)] (L : BUP U D)

local notation "R" => U.ranked A

def Receives (v : ∀ i, AF (C i).triCat.ac (A i)) (V : AF K.cat.triCat.ac (R).cat) : Prop :=
  ∃ g : K.Gather R v, g.get = V

variable {K L}
variable {v : ∀ i, AF (C i).triCat.ac (A i)}
variable {w : ∀ i, AF (D i).triCat.ac (A i)}
-- statement variables avoid shadowing plan alias
variable {V : AF K.cat.triCat.ac (U.ranked A).cat}
variable {W : AF L.cat.triCat.ac (U.ranked A).cat}

omit [Serre.Available] in
private lemma ok_transfer {x y} (h : (R).ok x) (a : ∀ i, IsoA (x i) (y i)) : (R).ok y := by
  obtain ⟨r,h⟩ := h
  exact ⟨r,h.mono fun i hi => ((len _).iso (a i)).symm.trans_le hi⟩

private lemma letterFlip (x y x' y' : (R).cat)
    (a : ∀ i, IsoA (x.rep i) (x'.rep i)) (b : ∀ i, IsoA (y.rep i) (y'.rep i)) (f g)
    (e : ∀ i, Flip (a i) (b i) (f i) (g i)) :
    Flip ((R).iso x x' a) ((R).iso y y' b) ((R).map x y f) ((R).map x' y' g) := by
  change _ ≫ₐ (R).map .. = (R).map .. ≫ₐ _
  rw [← ULPlan.map_seq,← ULPlan.map_seq]
  exact congrArg _ (funext e)

lemma Receives.through [Stable K.pre] [Stable L.pre] (h : Receives L w W)
    (p : AF K.pre.triCat.ac L.pre.triCat.ac)
    (a : AI ((acFunctor K.q.h).seq V) ((p.seq (acFunctor L.q.h)).seq W))
    (c : ∀ i, AI ((p.seq (acFunctor (L.eval i).h)).seq (w i))
      ((acFunctor (K.eval i).h).seq (v i))) :
    Receives K v V := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨⟨V,fun X => ok_transfer (g.ok (p X)) (fun i => (c i).app X),
    fun X => (a.app X).trans ((g.app (p X)).trans ((R).iso _ _ fun i => (c i).app X)),?_⟩,rfl⟩
  intro X Y f
  exact Flip.next (a.natural (K.pre.triCat.packMor f))
    (Flip.next (g.natural (p.map (K.pre.triCat.packMor f)))
      (letterFlip _ _ _ _ _ _ _ _ fun i => (c i).natural (K.pre.triCat.packMor f)))

lemma Receives.redirect [Stable K.pre] (h : Receives K v V)
    {v' : ∀ i, AF (C i).triCat.ac (A i)} (i : ∀ i, Nonempty (AI (v i) (v' i))) :
    Receives K v' V :=
  h.through (.id _) (.refl _) (fun j => ((i j).some.pre (acFunctor (K.eval j).h)))

/-- An isomorphism of functors, additive category format. -/
def aiso {C D : DGCat.{0}} [Stable C] [Stable D] {F G : C.Obj ⥤ D.Obj}
    [F.Additive] [G.Additive] (e : F ≅ G) : AI (acFunctor F) (acFunctor G) where
  app x := acIso (e.app x)
  natural f := e.hom.naturality f

lemma Receives.along [Stable K.pre] [Stable L.pre] (h : Receives L w W)
    (f : ∀ i, (C i).Obj ⥤ (D i).Obj) [∀ i, (f i).Additive]
    (F : K.cat.Obj ⥤ L.cat.Obj) [F.Additive]
    (p : K.pre.Obj ⥤ L.pre.Obj) [p.Additive]
    (a : p ⋙ L.q.h ≅ K.q.h ⋙ F) (b : ∀ i, p ⋙ (L.eval i).h ≅ (K.eval i).h ⋙ f i) :
    Receives K (fun i => (acFunctor (f i)).seq (w i)) ((acFunctor F).seq W) :=
  h.through (acFunctor p) ((aiso a.symm).post W) (fun i => (aiso (b i)).post (w i))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
