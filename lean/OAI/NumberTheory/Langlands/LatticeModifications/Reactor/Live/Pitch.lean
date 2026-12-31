module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Split
import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Wager

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

set_option autoImplicit false
open Dusk Twilight Supply ArithmeticIntersections.Arith FundamentalCurve

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws] {a : Watch W T}
  (on : Live a) (M : T.Lock) (d : Entry W T)
  (s : Style S) (f : Face) (x : Col → S.clock.Color)
  (ready : s.Ready d.l) (short : s.Short d.o.p f x)

include on ready short

public theorem Live.fixed_of_sample (h : Sample (row a M d s x) f) : Fixed M := by
  apply on.fixed M d s f x ready short
  have eq : (row a (large M) d s x).turn.comp (orbit M).inc = (row a M d s x).turn := by
    unfold row
    dsimp only
    rw [WireSys.Emb.comp_assoc]
    exact congrArg _ (WireSys.Emb.ext (fun _ => rfl))
  obtain ⟨I, U, A, z, rate, u, wins, near⟩ :=
    Sample.displacements (G := orbit M) (x := row a (large M) d s x)
      (by rw [eq]; exact h)
      (on.backs (large M) d s f x ready short)
      (on.hydra (large M) (fixed_large M) (fun _ => d) s f x (fun _ => ready) (fun _ => short))
  exact fun g => ⟨I, U, A, z, rate, u, wins, near.mono (fun _ hn => hn g)⟩

public theorem Live.fixed_of_heard (h : Heard (row a M d s x) f) : Fixed M :=
  on.fixed_of_sample M d s f x ready short h.sample

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
