module
public import OAI.NumberTheory.Langlands.Reservoir.Yard
public import OAI.NumberTheory.Langlands.DG.Performance.Splash
public import OAI.NumberTheory.Langlands.Reservoir.River.Rock

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open _root_.CategoryTheory
variable {E : DGCat.{0}} [Stable E]

open Bench

/-- Row-and-seat data used for Passive period press. -/
structure Deckhand (y : (G).Rep E.Obj) (s : Performance E H.thread) where
  clear : H.Open
  iso (x a) : (s.actor a).h.obj (y.obj x) ≅ y.obj (Hedge.loaded x a)
  push (x) {a c} (g : Mor a c) :
    s.splash g (y.obj x) ≫ (iso x c).hom = (iso x a).hom ≫ y.map ((clear.carriage eff).push x g)

namespace Deckhand
variable {y : (H.grove.seeds eff).Rep E.Obj} {s : Performance E H.thread}
  (e : Deckhand y s) {Q : Price E.triCat}

include e in
lemma island
    (fac : ∀ a, Q.Factor Q (fun X => s.action X a) (Thread.wt a))
    (x) : Island y Q x where
  high a _ h := Q.high_iso ((fac a).high h) (e.iso x a)
  low a _ h := Q.low_iso ((fac a).low h) (e.iso x a)
  charge a := ((Q.Z_iso (e.iso x a)).symm.trans ((fac a).charge _)).trans (by rfl)

lemma splash_rock (x) {a : H.thread} {g : Mor a a} {d}
    (h : R.Rock U g d) :
    ∃ p, Anchor d (Hedge.loaded x a) p ∧
      s.splash g (y.obj x) ≫ (e.iso x a).hom = (e.iso x a).hom ≫ y.map p :=
  ⟨_, anchor_load e.clear x a (Thread.wire g) h.annual (.of_forall fun _ => Stored.supports_passive ..),
    e.push x g⟩

lemma aboard [Serre.Available.{0}] [Brew] {w} (h : Sails w y) (k : H.Oar)
    (x) {a c : H.thread} (g : Mor a c) :
    s.splash g (y.obj x) ≫ (e.iso x c).hom =
      (e.iso x a).hom ≫ (h.feed k x).valve a c (Thread.wire g) := by
  change _ = _ ≫ y.map (k.edge x a c _)
  rw [k.edge_wire]
  exact e.push x g

end Deckhand
end OAI.NumberTheory.Langlands.Reservoir
