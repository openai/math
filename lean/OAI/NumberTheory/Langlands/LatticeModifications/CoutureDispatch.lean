module

public import OAI.NumberTheory.Langlands.LatticeModifications.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Passkey

/-!
# Dispatching horizontal year moves

Immediate criteria useful outside the Hanger street, including
single-visit ingress at a Palace.

* A horizontal source embedded in an actual system automatically
  qualifies. Thus the existence kit gives a rank dress here via
  `Warehouse.Silk.hasDress`.
* **Any** rank dress then works for the movement kit.
* In particular a static visit needs only width-farness.

The active criterion does *not* ensure that passive ribbon
appointments pass to one another.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [Reamp.{0}] [Serre.Available.{0}]
  [RankQuotients.{0}] [TicketKit]
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}
  {b : U.Branch V}

namespace Warehouse

theorem done_horizontal (W : Warehouse S) [W.Equipped]
    {X Y : WireSys W.bg.N}
    (x : W.Silk X) (y : W.Silk Y)
    (d : RankDress X.op W.M) (e : RankDress Y.op W.M)
    {p : Route I J X Y} (r : p.Real b) :
    W.hall.Done d b (fun _ => W.hall.look e) p :=
  Hallway.fire W.foundryReady.on (x.keyed _)
    (Eventually.of_forall fun _ => y.keyed _)
    (Route.look_clear _ _ r)

end Warehouse

namespace Palace

variable [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) [W.Equipped] [W.Installed]
  {X : WireSys W.bg.N} {q : Nat.Primes} {e : (W.B.prime q).Eval}

omit [Reamp] [Serre.Available] [RankQuotients] [TicketKit] in
lemma silk_visit (t : X.Emb (W.act q e).outpost.sys) : W.Silk X :=
  (W.silk_actual q e).of_emb t

theorem done_visit (t : X.Emb (W.act q e).outpost.sys)
    (d : RankDress X.op W.M)
    {w : J → ℝ} (far : b.Far w) :
    W.hall.Done d b (W.poster q e ∘ w) (fun _ _ => t.spec) :=
  Hallway.fire W.foundryReady.on ((W.silk_visit t).keyed _)
    (Eventually.of_forall fun _ => W.poster_keyed _ _ _)
    (W.clear_visit _ _ t far)

theorem done_after (x : W.Silk X)
    (d : RankDress X.op W.M)
    {p : Route I J X (W.act q e).outpost.sys} (r : p.Real b)
    {c : V.Branch Z} {w : K → ℝ} (far : c.Far w) :
    W.hall.Done d (b.trans c) (W.poster q e ∘ w) (fun i k => p i (c.base k)) :=
  Hallway.fire W.foundryReady.on (x.keyed _)
    (Eventually.of_forall fun _ => W.poster_keyed _ _ _)
    (W.clear_after _ _ r far)

end Palace
end OAI.NumberTheory.Langlands.LatticeModifications
