module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Represent
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.Eval
public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# PP displays for the P4 generation step

Paper 4: context images in a single component, with free projective cells.
This is the input to the row-inversion step, and also to global comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}

/-- Assumptions in each year: normalized, rich, covering and powered. -/
structure Live (e : B.Eye W) : Prop where
  scale : e.scale = 1
  rich : e.Rich
  cover (Y : W.C) : ∃ (X : B.N) (f : Mor (e.eval X) Y), f.Epic
  power : Nonempty e.Power

variable (R : Graded B.N G) (e : B.Eye W)

/-- Whisker with a fixed packet. -/
def wr (y : Pkt B.N G) : AF (pktAc R e.active) (pktAc R e.active) where
  obj x := Pkt.mul x y
  map f := Mat.wr f y
  map_aid _ := Mat.wr_id ..
  map_seq _ _ := Mat.wr_seq ..
  map_add _ _ := Mat.wr_add ..

/-- Context evaluation, on the raw matrix category of packets.
Uses all arrows available at the Eye, not just raw integral arrows. -/
def context (y : Pkt B.N G) : AF (pktAc R e.active) W.C :=
  (wr R e y).seq (Mat.evalFunctor R e.active)

/-- A PP display for any set of allowed grades.
Packets supported on those grades are called funded; `E` is total for convenience. -/
structure Display where
  H : Heart
  j : AF (pktAc R e.active) H.C
  generates : j.Generates
  allowed : G → Prop
  E : Pkt B.N G → AF H.C W.C
  exact (y) : (E y).Exact
  read (y) : (∀ a, allowed (y.term a).g) → AI (j.seq (E y)) (context R e y)

def Display.Funded {R : Graded B.N G} {e : B.Eye W} (D : Display R e)
    (y : Pkt B.N G) : Prop :=
  ∀ a, D.allowed (y.term a).g

/-- PP display with free projective cells. -/
structure Screen extends Display R e where
  socket (v : G) : allowed v →
    Socket j (E (.atom v (tUnit B.N))) (Pkt.atom (-v) (tUnit B.N)) (e.eval (tUnit B.N))

end OAI.NumberTheory.Langlands.LatticeModifications.Console
