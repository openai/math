module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Meld

/-!
# Relay criterion between two projectors
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

variable {K' : Ac.{0}} [Tensor K'] {I' J' : Type}
variable {D' : Type} [AddCommGroup D'] {e' : D' → Prop}
variable {x' : Lot K' I'} {y' : Lot K' J'}
variable {b' : x'.U.Branch y'.U} {P' : Projector x' y' b'}

/-- A common sale on every edge lifted along a core-seed comparison. -/
structure Relay
    (ad : P.Admits) (ad' : P'.Admits)
    (f : Graph.Map x.core.graph x'.core.graph)
    (g : Graph.Map y.core.graph y'.core.graph) : Prop where
  obj (i) : g.obj (ad.image i) = ad'.image (f.obj i)
  arrow (i j : x.core.V) (w : x.core.edge i j) :
    ∃ (s : P.Sale (c := i.val) (d := j.val) w)
      (t : P'.Sale (c := (f.obj i).val) (d := (f.obj j).val)
        (f.map (i := i) (j := j) w)),
      HEq (g.map (i := ad.image i) (j := ad.image i) s.den) t.den ∧
      HEq (g.map (i := ad.image i) (j := ad.image j) s.num) t.num

omit [Serre.Available] in
private lemma horizontal {G H : Graph} {x y x' y' : G.Obj}
    (hx : x = x') (hy : y = y') {w : G.edge x y} {w' : G.edge x' y'}
    (e : HEq w w') (u : H.Obj) :
    HEq (Graph.BoxEdge.horizontal (H := H) w u) (Graph.BoxEdge.horizontal (H := H) w' u) := by
  subst x' y'
  rw [eq_of_heq e]

omit [Serre.Available] in
private lemma some_heq {α β : Type} {a : α} {b : β} (e : HEq a b) : HEq (some a) (some b) := by
  cases e
  rfl

lemma Relay.meld
    {ad : P.Admits} {ad' : P'.Admits}
    {f : Graph.Map x.core.graph x'.core.graph}
    {g : Graph.Map y.core.graph y'.core.graph}
    (h : Relay ad ad' f g)
    (yaw : Graph.Map (relief e) (relief e')) :
    ((ad.signal e).push (g.box yaw)).Meld
      ((ad'.signal e').pull (f.box yaw)) := by
  constructor
  · rintro ⟨i,u⟩
    exact congrArg (fun v => (v,yaw.obj u)) (h.obj i)
  intro i j w
  cases w with
  | @horizontal i j w z =>
    obtain ⟨s,t,d,n⟩ := h.arrow i j w
    refine ⟨s,t,some_heq (horizontal (h.obj i) (h.obj i) d (yaw.obj z)),
      horizontal (h.obj i) (h.obj j) n (yaw.obj z)⟩
  | @vertical i u v w =>
    refine ⟨(),(),?_,?_⟩
    · change HEq (none (α := (y'.core.seeds e').edge (g.obj (ad.image _),_)
          (g.obj (ad.image _),_))) _
      rw [h.obj]
      rfl
    · change HEq (Graph.BoxEdge.vertical (g.obj (ad.image _)) (yaw.map w)) _
      rw [h.obj]
      rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
