module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Bearing
public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.DG.Graph.Ride

/-!
# Lifting rides to handles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Kneeboard Graph Rep Crank
open scoped Ac

namespace Crew

variable {N : Ac.{0}} [Tensor N] {C : DGCat.{0}} [Stable C]
variable (t : Performance C N)

variable {Q : Graph} (r : Rudder Q (shape N))

omit [Tensor N] in
def wagon : Q.Carriage N where
  sit v a := (r.turn a).obj v
  edge e a := (r.turn a).map e
  push v _ _ e := r.push e v

lemma handle (X : Q.Rep C.Obj) (h : (wagon r).Rides X.trace t.action) :
    Nonempty (Handle r (Crank.shadow (crew t)) X) := by
  obtain ⟨i, e, p⟩ := h
  refine ⟨⟨fun a => isoMk (fun v => (i v a).untri) ?_, ?_⟩⟩
  · intro v w f
    change (line t a).map (X.map f) ≫ _ = _
    erw [← mono]
    exact e f a
  · intro a b g v
    change (edge t g).app (X.obj v) ≫ _ = _
    erw [← edge_id]
    exact p v g

open PIT Bench

variable {I D : Type} {M : Machine I} {H : Hedge M}
variable [AddCommGroup D] (eff : D → Prop)
variable (o : H.Open) (r : AF N H.thread)

def horizontal : Rudder H.grove.graph (shape N) where
  turn a := {
    obj := fun v => H.attach v (r a)
    map := fun g => o.spectate g (r a).1 }
  push {a b} e v :=
    let g i := (M.bench i).A.wl (v.1.aux i) (Thread.wire (r.map e) i)
    ⟨Shoot.fromWire M _ _ rfl g, o.fromWire (x := (H.attach v (r a)).1)
      (y := (H.attach v (r b)).1) rfl
      (.of_forall fun i => ((M.bench i).s.supports_passive _ _).wl _)⟩

omit [Tensor N] in
lemma horizontal_ok :
    wagon ((horizontal o r).rear eff) = (o.carriage eff).restrict r := by
  unfold wagon Carriage.restrict
  congr 1
  funext x y g a
  cases g <;> rfl

lemma pennant [Abel N] [Measured N] {k : Bench.Cart M.bench N}
    (X : (H.grove.seeds eff).Rep C.Obj) (h : (o.cart eff k).Rides X.trace t.action) :
    ∃ r : Rudder H.grove.graph (shape N),
      Nonempty (Handle (r.rear eff) (Crank.shadow (crew t)) X) := by
  refine ⟨horizontal o (k.send H.st.U), handle t _ X ?_⟩
  rw [horizontal_ok]
  exact h

end Crew
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
