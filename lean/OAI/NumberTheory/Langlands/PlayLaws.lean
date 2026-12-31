module

public import OAI.NumberTheory.Langlands.Performance
public import OAI.NumberTheory.Langlands.DG.PlayRestrict

/-!
# Transferring action coherences to diagrams

An action by enhanced endofunctors acts also on diagrams.
When the action laws at the identity endofunctor hold (enhanced
pentagon and triangle), they hold on all diagrams by restriction.
And those two laws can themselves be verified under a generation
hypothesis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace Orch.Bridge
variable {C E A : Ac.{0}} [Tensor A] {s : ActionA C A} {T : Orch E A} {i : AF C E}

def exportMod (b : Bridge s.orch T i) (h : s.Coherent) (k : T.Sound) :
    s.ModData (T.action k) i where
  move := (b.modData (ActionA.sound h) k).move
  natural f g := by
    have n : s.map f (aid _) ≫ₐ s.map (aid _) g = s.map f g := by
      rw [← s.map_seq,Mor.seq_aid,Mor.aid_seq]
    rw [← n]
    exact (b.modData (ActionA.sound h) k).natural f g
  assoc := (b.modData (ActionA.sound h) k).assoc
  unit := (b.modData (ActionA.sound h) k).unit

end Orch.Bridge

namespace DG.Play
open _root_.CategoryTheory
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {D E : DGCat.{0}} [Stable D] [Stable E] {A : Ac.{0}} [Tensor A]
  (S : Play D A) (T : Play E A)

lemma right_arrow {x y : D.triCat.ac} (f : Mor x y) (a) :
    S.action.map f (aid a) = (S.orch.obj a).map f :=
  S.actMap_aid (X := x) (Y := y) f a

lemma left_arrow (x) {a b} (g : Mor a b) :
    S.action.map (aid x) g = (S.orch.map g).app x := by
  exact ((congrArg (· ≫ₐ (S.orch.map g).app x) ((S.orch.obj a).map_aid x))).trans (Mor.aid_seq _)

variable {S T}

def via {i : AF D.triCat.ac E.triCat.ac} (b : S.action.ModData T.action i) :
    Orch.Bridge S.orch T.orch i where
  square a := ⟨⟨fun x => b.move x a, fun f => by
    have e := b.natural f (aid a)
    rw [right_arrow, right_arrow] at e
    exact e⟩⟩
  map g x := by
    have e := b.natural (aid x) g
    rw [i.map_aid, left_arrow, left_arrow] at e
    exact e
  assoc a c x := by
    have e := b.assoc x a c
    erw [right_arrow, ← Mor.seq_assoc] at e
    exact e.symm
  unit x := (Mor.seq_aid _).trans (b.unit x).symm

variable (S)

def Coherent : Prop :=
  (S.post D.bar).orch.Laws D.eta

lemma Coherent.post {S : Play D A} (h : S.Coherent) (K : Shape) : (S.post K).orch.Sound := by
  intro x
  let y : Diag K D := x
  have e : (S.post K).orch.Laws (D.eta.comp y) :=
    (via (S.tight_pull D.bar y.barMap).modData).carry h
  rw [DGCat.Obj.eta_comp] at e
  exact e

lemma Coherent.sound {S : Play D A} (h : S.Coherent) : S.orch.Sound :=
  fun x => (via (S.tight_vert D.bar x).modData).carry h

/-- Criterion from a generating family. -/
lemma coherent_of {J : Type} (x : J → D.triCat.ac) (hx : ∀ j, S.orch.Laws (x j))
    (P : Enh D D → Prop) (one : P D.eta)
    (next : ∀ F, P F → ∀ a, P ((S.obj a).comp F))
    (ext : ∀ {F G}, P F → P G → ∀ {u v : F ⟶ G},
      (∀ j, atV u (x j) = atV v (x j)) → u = v) :
    S.Coherent := by
  have mem (w) : P ((S.post D.bar).orch.word w D.eta) := by
    induction w with
    | nil => exact one
    | cons a w ih =>
      change P (((S.post D.bar).obj a).ob ((S.post D.bar).orch.word w D.eta))
      erw [post_ob]
      exact next _ ih a
  intro v w t u h
  refine ext (mem v) (mem w) (fun j => ?_)
  exact ((via (S.tight_vert D.bar (x j)).modData).compat (X := D.eta) t u).mp (hx j h)

end DG.Play
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.DG.Play
open _root_.CategoryTheory
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {D : DGCat.{0}} {A : Ac.{0}} [Tensor A]

/-- The data for a play, without the laws. -/
structure Parts (F : A → Enh D D) where
  map {a b} (f : Mor a b) : F a ⟶ F b
  assoc (a b) : (F b).comp (F a) ≅ F (a ⊗ₒ b)
  unit : F (tUnit A) ≅ D.eta

namespace Parts
variable [Stable D] {F : A → Enh D D} (p : Parts F)
open OverAF

def orch : Orch D.triCat.ac A where
  obj a := acFunctor (F a).h
  map f := ⟨fun X => atV (p.map f) X,
    fun {X Y} g => @atV_nat _ _ _ _ (p.map f) X Y g⟩
  assoc a b := ⟨fun X => acIso (isoV (p.assoc a b) X), by
    intro X Y g
    have e := @atV_nat _ _ _ _ (p.assoc a b).hom X Y g
    erw [DGCat.Obj.comp_h_map] at e
    exact e⟩
  unit := ⟨fun X => acIso (isoV p.unit X), by
    intro X Y g
    have e := @atV_nat _ _ _ _ p.unit.hom X Y g
    erw [DGCat.eta_h_map] at e
    exact e⟩

variable {J : Type} (x : J → D.triCat.ac)

set_option backward.isDefEq.respectTransparency.types false in
def extend (h : ∀ j, p.orch.Laws (x j))
    (P : Enh D D → Prop) (atom : ∀ a, P (F a))
    (two : ∀ a b, P ((F b).comp (F a)))
    (ext : ∀ {G H}, P G → P H → ∀ {u v : G ⟶ H},
      (∀ j, atV u (x j) = atV v (x j)) → u = v) :
    Play D A where
  obj := F
  map := p.map
  assoc := p.assoc
  unit := p.unit
  id a := ext (atom _) (atom _) (fun j => by
    rw [atV_id]
    exact (h j).id a)
  comp f g := ext (atom _) (atom _) (fun j => by
    rw [atV_comp]
    exact (h j).comp f g)
  add f g := ext (atom _) (atom _) (fun j => by
    rw [atV_add]
    exact (h j).add f g)
  natural f g := ext (two _ _) (atom _) (fun j => by
    rw [atV_comp, atV_comp, atV_comp, atV_postMap, atV_preMap]
    exact (h j).natural f g)

lemma lift {C : Ac.{0}} (s : ActionA C A) (hs : s.Coherent)
    (i : AF C D.triCat.ac) (b : Orch.Bridge s.orch p.orch i)
    (P : Enh D D → Prop) (one : P D.eta)
    (atom : ∀ a, P (F a)) (seq : ∀ {G H}, P G → P H → P (H.comp G))
    (ext : ∀ {G H}, P G → P H → ∀ {u v : G ⟶ H},
      (∀ j, atV u (i j) = atV v (i j)) → u = v) :
    ∃ t : Play D A, t.Coherent ∧ Nonempty (s.ModData t.action i) := by
  have h j : p.orch.Laws (i j) := b.carry (ActionA.sound hs j)
  let t := p.extend i h P atom (fun a c => seq (atom a) (atom c)) ext
  have e : p.orch = t.orch := rfl
  let b' : Orch.Bridge s.orch t.orch i := e ▸ b
  have ht := t.coherent_of i
    (fun j => b'.carry (ActionA.sound hs j)) P one (fun _ g a => seq g (atom a)) ext
  exact ⟨t,ht,⟨b'.exportMod hs ht.sound⟩⟩

end Parts
end OAI.NumberTheory.Langlands.DG.Play
