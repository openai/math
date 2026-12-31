module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GreenThumb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse

/-!
# Dendrite: horizontal unit readings after insertion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory Supply

variable {I D ι : Type} {M : Machine I}

/-- Authorization of the width-zero pulse on `Y` at its literal year.
Used together with Usage; `T.Nice` provides permitsSow and support. -/
def Edict.melon (e : Edict M D ι) [Zero D] {Y} (g : Coins M Y) : Prop :=
  let v : Pulse M Y := fun i _ => g i
  e.guard.OK e.st.U (Pulse.shot v) ∧
    e.toOrders.Pulses e.st.U ⟨0, fun i => (Y i).width, 0⟩ v

def Turnip.Juicy (T : Turnip M) [Zero D] (e : Edict M D ι) : Prop :=
  ∀ {Y} (g : Coins M Y), T.green g → e.melon g

/-- Authorized horizontal shoot insertions are read as units;
both in a Playbill and separately after a context.
-/
class Dendrite : Prop where
  context {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {e : Edict M D ι} {r : Reader M D} {H : Hedge M} {T : Turnip M}
    {a b : Grain M.N} {f : Shoot M a b} (x : Context M D) (d : D) :
    e.Basic → r.Verified e → H.st = e.st → H.guard = e.guard →
    T.Juicy e → T.Sown H f → H.Grown a → H.Grown b →
    x.OK e.st → x.Use e.st a.w → x.Use e.st b.w →
    e.head.Live (x.sheet * a.sheet d).tag →
    e.head.Live (x.sheet * b.sheet d).tag →
      Mor.IsIso (r.map (x.sheet * a.sheet d) (x.sheet * b.sheet d)
        (f.mx.wl x.sheet.box))

  horizontal {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {B : Playbill M D ι} {T : Turnip M}
    {a b} (f : B.grove.edge a b) :
    B.Setup → B.edict.Basic → B.reader.Verified B.edict →
    T.Juicy B.edict → T.Sown B.grove.hedge f.shoot →
    ∀ d p, B.roll.live (a,d) p → B.roll.live (b,d) p →
      IsIso (B.roll.stroke (.horizontal f d) p)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
