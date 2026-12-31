module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.DG.Graph.Carriage

/-! # Spectator edges on raw seeds -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG Supply Bench Filter
open scoped Ac

variable {I : Type}

abbrev Machine.thread (M : Machine I) (U : UFrame I) :=
  Bench.thread U M.bench

variable {M : Machine I} {x y : Grain M.N}

/-- Whisker by an auxiliary. -/
def Shoot.spectate (f : Shoot M x y) (X : ∀ i, M.N i) :
    Shoot M (x.wr X) (y.wr X) :=
  fun i => (f.val i).whiskR (X i)

namespace Hedge
variable (H : Hedge M)

/-- No extra restrictions on edges. -/
def Open := H.guard = Guard.any M

abbrev thread := M.thread H.st.U

namespace Open
variable {H} (k : H.Open)
include k

lemma fromWire (h : x.w = y.w)
    {f : ∀ i, (M.bench i).Arr (x.aux i) (y.aux i)}
    (hf : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (f i)) :
    H.Legal (Shoot.fromWire M _ _ h f) where
  width := .of_forall fun _ => by rw [Grain.year,Grain.year,h]
  accepts := .of_forall fun i => by rw [k]; trivial
  supports := hf.mono fun i t => by
    let g := Car.pure (M.R i) (M.bench i).A (f i)
    have q : (M.bench i).s.Supports (H.region i) g.arr :=
      t.seq ((M.bench i).s.supports_passive _ _)
    have r (l : Grade) (e : 0 = l) :
        (M.bench i).s.Supports (H.region i) (g.regrade e).arr := by subst l; exact q
    exact r _ _

def spectate (g : H.Arrow x y) (X : ∀ i, M.N i) :
    H.Arrow (x.wr X) (y.wr X) where
  shoot := g.shoot.spectate X
  legal := {
    width := g.legal.width
    accepts := .of_forall fun i => by rw [k]; trivial
    supports := g.legal.supports.mono fun i t => by
      let s := (M.bench i).s
      exact (s.supports_passive _ _).seq
        (((t.wl _).seq (s.supports_passive _ _)).seq (s.supports_passive _ _)) }

end Open
variable {D : Type} [AddCommGroup D] (eff : D → Prop)

abbrev attach (v : H.grove.V) (X : H.thread) : H.grove.V :=
  ⟨v.1.wr X.1, v.2.usage, v.2.width,
    (show H.thread from (⟨v.1.aux, v.2.bound⟩ : H.thread) ⊗ₒ X).2⟩

variable {H} (k : H.Open)

def Open.static (v w : H.grove.V) (h : v.1.w = w.1.w)
    (f : ∀ i, (M.bench i).Arr (v.1.aux i) (w.1.aux i))
    (t : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (f i)) (d : D) :
    (H.grove.seeds eff).edge (v,d) (w,d) :=
  @Graph.BoxEdge.horizontal H.grove.graph (relief eff) v w
    ⟨Shoot.fromWire M _ _ h f, k.fromWire h t⟩ d

def Open.carriage : (H.grove.seeds eff).Carriage H.thread where
  sit v X := (H.attach v.1 X,v.2)
  edge e X := match e with
  | @Graph.BoxEdge.horizontal _ _ v u g d => @Graph.BoxEdge.horizontal H.grove.graph
      (relief eff) (H.attach v X) (H.attach u X) (k.spectate g X.1) d
  | .vertical v e => Graph.BoxEdge.vertical (G := H.grove.graph) (H.attach v X) e
  push v X Y f :=
    let g i := (M.bench i).A.wl (v.1.1.aux i) (Thread.wire f i)
    k.static eff (H.attach v.1 X) (H.attach v.1 Y) rfl g
      (.of_forall fun i => ((M.bench i).s.supports_passive _ _).wl _) v.2

end Hedge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
