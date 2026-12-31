module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PieceLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Focus
import OAI.NumberTheory.Langlands.AG.RedCore

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

open GD Rain Ordnance
variable {R : Roster} {S : Shape R}
  {D : Setting R}

namespace Clasp.Focus

variable {a : ℕ} {c : Clasp S} {X : Film D S} {e : (X.O.level : ℕ∞) ≤ c.l}
  {s : X.Y.gd.Pixel} {d : D.Stone}
  (F : c.Focus a X.O.level) (q : c.Choice X.screen e d)
  {A B : R.Alg}

variable [PerfectRing A R.p]

lemma pick {b : Badge S A} {z} (k : F.aligns b z) :
    q.pick.app z = X.r.pick b.inspector d := by
  let y : c.markedSpace X.screen e A :=
    ⟨(X.r.pick b.inspector d,z),(X.r.base ..).trans <|
      (b.forget_low e).symm.trans <| congrArg _ (F.low k)⟩
  refine (q.eq_iff y).mpr fun p => ?_
  obtain ⟨P,φ,rfl⟩ := Prism.of_prime p
  have kk := F.map φ k
  refine ⟨P,_, (b.map φ).inspector,d,
    ⟨F.low kk,F.rel kk,fun _ _ _ => Iff.rfl,?_⟩,point_map φ y _⟩
  exact ((X.r.map ..).trans (congrArg (fun i => X.r.pick i d) (b.map_inspector φ))).symm


include q in
lemma test (y : (X.hearth c e).space A) (x : RootPt X.Y A)
    (r : y.1.1 = x.pt) (k : F.aligns x.badge y.1.2) :
    ((X.hearth c e).space.red (c.spot X e s d)).mem y ↔
      (X.r.piece s a d).Mem x := by
  have := isReduced_of_pfrob_bij R.p A
  rw [mem_red_iff]
  change (∀ p, point ((X.wall c e).app y) p ∈ c.locus X.screen e d ∧
    point y.1.1 p ∈ s.set) ↔ _
  rw [forall_and,← q.eq_iff]
  change ((q.pick.app y.1.2 = X.Y.map.app y.1.1) ∧ _) ↔ _
  rw [F.pick q k,r]
  exact ⟨fun h => ⟨(F.total _).mp ⟨_,k⟩,h.1,h.2⟩,fun h => ⟨h.event,h.selected⟩⟩

/-- Annotations of the finite lens point, by a true root. -/
structure Note (x : RootPt X.Y A) (y : c.lens X e s d A) : Prop where
  pt : y.1.1.1 = x.pt
  aligns : F.aligns x.badge y.1.1.2

include q in
lemma casts (x : RootPt X.Y A) (h : (X.r.piece s a d).Mem x) :
    ∃ y : c.lens X e s d A, F.Note x y := by
  obtain ⟨z,k⟩ := (F.total _).mpr h.pole
  let y : (X.hearth c e).space A :=
    ⟨(x.pt,z),x.low.symm.trans ((x.badge.forget_low e).symm.trans
      (congrArg _ (F.low k)))⟩
  exact ⟨⟨y,(F.test q y x rfl k).mpr h⟩,rfl,k⟩

lemma note_unique {x : RootPt X.Y A} {y z : c.lens X e s d A}
    (i : F.Note x y) (j : F.Note x z) : y = z :=
  Subtype.ext (Subtype.ext (Prod.ext (i.pt.trans j.pt.symm) (F.unique i.aligns j.aligns)))

lemma note_map [PerfectRing B R.p] {x : RootPt X.Y A} {y : c.lens X e s d A}
    (i : F.Note x y) (φ : A ⟶ B) :
    F.Note (x.map φ) ((c.lens X e s d).map φ y) :=
  ⟨congrArg (X.Y.space.map φ) i.pt, F.map φ i.aligns⟩

end Clasp.Focus
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
