module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening.Signal

/-!
# Comparing widths on emissions by lowering sales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications PIT DG _root_.CategoryTheory

namespace DG.Graph

private theorem edge_loop (G H : Graph) (i : G.Obj) (j : H.Obj)
    (e : (G.box H).edge (i,j) (i,j)) :
    (∃ f : G.edge i i, e = .horizontal f j) ∨
      (∃ g : H.edge j j, e = .vertical i g) := by
  cases e with
  | horizontal f => exact .inl ⟨f,rfl⟩
  | vertical _ g => exact .inr ⟨g,rfl⟩

theorem Map.loop_surj_box {G H G' H' : Graph} {f : G.Map G'} {g : H.Map H'}
    (a : ∀ i, Function.Surjective (f.map (i := i) (j := i)))
    (b : ∀ i, Function.Surjective (g.map (i := i) (j := i))) :
    ∀ i, Function.Surjective ((f.box g).map (i := i) (j := i)) := by
  rintro ⟨i,j⟩ e
  rcases edge_loop _ _ _ _ e with ⟨e,rfl⟩ | ⟨e,rfl⟩
  · obtain ⟨d,rfl⟩ := a i e
    exact ⟨.horizontal d j, rfl⟩
  · obtain ⟨d,rfl⟩ := b j e
    exact ⟨.vertical i d, rfl⟩

end DG.Graph

namespace LatticeModifications.Emission
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {x : Lot K I} {y : Lot K J}
    {D : Type} [AddCommGroup D] {eff : D → Prop}

theorem Lot.take_loop_surj (x : Lot K I) (eff : D → Prop) :
    ∀ i, Function.Surjective ((x.take eff).map (i := i) (j := i)) :=
  Graph.Map.loop_surj_box (fun _ e => ⟨e,rfl⟩) (fun _ e => ⟨e,rfl⟩)

abbrev Lot.review (x : Lot K I) (u : Viewer x.M) : Lot K I :=
  { x with v := u }

variable [Serre.Available.{0}]
    {u : Viewer x.M} {v : Viewer y.M} {b : x.U.Branch y.U}
    (P : Projector x y b) (Q : Projector (x.review u) (y.review v) b)

namespace Projector

def Downgrades : Prop :=
  ∀ (c d : x.core.V) (f : x.Arrow c.val d.val) (s : Q.Sale f),
    P.scope.Sail c.val.atom d.val.atom f.shoot s.peg s.num.shoot

variable {P Q}

private lemma Downgrades.meld (h : P.Downgrades Q) (p : P.Admits) (q : Q.Admits) :
    (q.signal eff).Meld (p.signal eff) where
  obj _ := rfl
  arrow e := by
    cases e with
    | @horizontal c d f a =>
      obtain ⟨s⟩ := q.sale c d f
      let t : P.Sale f := ⟨s.peg,s.legal,s.num,h c d f s⟩
      exact ⟨s,t,.refl _,.refl _⟩
    | vertical => exact ⟨(),(),.refl _,.refl _⟩

theorem Downgrades.square {ι : Type} {L : Lab ι} {m : Seal.Mode}
    {A : Screen x eff L} {B : Screen y eff L}
    {C : Screen (x.review u) eff L} {E : Screen (y.review v) eff L}
    (h : P.Downgrades Q)
    {r θ φ}
    (k : (A.scene.bedplate m).Widening (C.scene.bedplate m) r θ)
    (l : (B.scene.bedplate m).Widening (E.scene.bedplate m) r φ)
    {s f g} (p : P.Emits m A B s f) (q : Q.Emits m C E s g) :
    Nonempty ((A.key m).post (θ ≫ g).h ≅ (A.key m).post (f ≫ φ).h) := by
  obtain ⟨i⟩ := p.carries
  obtain ⟨j⟩ := q.carries
  exact (k.pre _ (x.take_loop_surj eff)).signal
    (l.pre _ (y.take_loop_surj eff)) (h.meld p.admits q.admits)
    p.shows q.shows i j

end Projector
end LatticeModifications.Emission

end OAI.NumberTheory.Langlands
