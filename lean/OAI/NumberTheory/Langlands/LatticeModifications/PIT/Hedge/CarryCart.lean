module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.DG.Graph.Ride

/-! # Taking the cart along when entering a subdeck -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
open DG Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}
    {D E : Type} [AddCommGroup D] [AddCommGroup E]

abbrev hon (H : Hedge M) (p : D → Prop) {x y : H.grove.V} (d : D)
    (g : H.Arrow x.1 y.1) : (H.grove.seeds p).edge (x,d) (y,d) :=
  @Graph.BoxEdge.horizontal H.grove.graph (relief p) x y g d

variable {N : Ac.{0}} [Abel N] [Measured N] [Tensor N]
    {C : DGCat.{0}} [Stable C]

def AE (H : Hedge M) {p : D → Prop}
    (v : (H.grove.seeds p).Rep C.Obj) : Prop :=
  ∀ (x y : H.grove.V) (d) (g g' : H.Arrow x.1 y.1),
    (∀ᶠ i in H.st.U.f, g.shoot.val i = g'.shoot.val i) →
    v.speak (H.hon p (x := x) (y := y) d g) =
    v.speak (H.hon p (x := x) (y := y) d g')

variable {H : Hedge M} {p : D → Prop} {q : E → Prop}
    (o : H.Open) (k : Bench.Cart M.bench N)

lemma yaw {v : (H.grove.seeds q).Rep C.Obj} {s : ActionA C.triCat.ac N}
    (f : (relief p).Map (relief q))
    (g : (o.cart q k).Rides v.trace s) :
    (o.cart p k).Rides (v.pre ((Graph.Map.id _).box f)).trace s := by
  obtain ⟨i,u,w⟩ := g
  let F := (Graph.Map.id H.grove.graph).box f
  refine ⟨fun x a => i (F.obj x) a, ?_, fun x => w (F.obj x)⟩
  intro x y e a
  have h := u (F.map e) a
  cases e <;> exact h

namespace Includes

variable {R : M.Revision} {K : Hedge (M.revise R)}
    (j : H.Includes K) (z : K.Open)

lemma ride {v : (K.grove.seeds q).Rep C.Obj}
    (f : (relief p).Map (relief q)) (a : K.AE v)
    {s : ActionA C.triCat.ac N} (g : (z.cart q k).Rides v.trace s) :
    (o.cart p k).Rides (v.pre (j.graph.box f)).trace s := by
  obtain ⟨i,u,w⟩ := g
  let F := j.graph.box f
  refine ⟨fun x b => i (F.obj x) b, ?_, ?_⟩
  · intro x y e b
    refine (u (F.map e) b).trans (congrArg (fun r => (i (F.obj x) b).hom ≫ₐ r) ?_)
    cases e with
    | vertical => rfl
    | @horizontal x y g d =>
      refine a _ _ _ _ _ ?_
      rw [← congrArg UFrame.f j.filter]
      exact (j.twin x.2 y.2 g.shoot).mono fun i t =>
        (t.whiskR (k.take i b)).clone_eq.symm
  · intro x b c h
    refine (w (F.obj x) h).trans (congrArg (fun r => (i (F.obj x) b).hom ≫ₐ r) ?_)
    refine a _ _ _ _ _ ?_
    rw [← congrArg UFrame.f j.filter]
    exact j.covers.mono fun i t => ((Car.Twin.pure _ t _).regrade _).clone_eq.symm

end Includes
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
