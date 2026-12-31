module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.Return
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.String
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Radiate
import OAI.NumberTheory.Langlands.LatticeModifications.Silk

/-!
# Loop eligibility at the seat

The aperture stays funded along both copies and *throughout*
the walk by the Loft. The trivial shift used to enter at the
slow copy comes from specializing the dress along identity.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Couture XP Dust Loop

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {P : Pulp W} {I : Type} {G : Face}

omit [Serre.Available] in
lemma Awake.ringing (w : P.Awake)
    {U : UFrame I} (ci : U.CI) (ne : G.Nonempty) (sub : G ⊆ P.face) :
    Ringing U P.seat.year P.seat.buttons (fun _ => S.clock.totalDim) P.ask G P.face where
  ci := ci
  once := ⟨(w.dawn U).sunrise ⊤, ne, sub⟩
  twice := ⟨(w.dawn _).sunrise ⊤, ne, sub⟩

omit [Serre.Available] in
lemma Loft.pledge [ChartKit] {o a rate} (l : P.Loft G o a rate)
    (w : P.Awake) (ne : G.Nonempty) (U : UFrame I) :
    Loop.pledge U P.seat.buttons (fun _ => S.clock.totalDim) P.ask G P.face a
      (P.seat.candle o) where
  backed {d m} st := by
    have deck : P.RankDeck G d m :=
      ⟨⟨ne, st.over.toUnder, st.covers⟩, st.ok⟩
    exact (P.seat.funds o st.age (l.brilliance deck).lit).backed
  aligns _ _ _ _ k := P.seat.aligns o w.ready k

open Filter _root_.Topology WireSys

variable [RankQuotients.{0}] [TicketKit] [W.Installed] [W.Equipped]

omit [VelocityKit] in
lemma echoFlame (P : Pulp W) (o : P.seat.Opals) (U : UFrame I) (G : Face) :
    EchoFlame U P.seat.buttons G (P.seat.candle o) := by
  let J := Σ _ : I, I
  let b : U.Branch (two U) := slowBranch U
  let d := P.seat.dress
  let look := W.hall.look d
  let e := Emb.id P.seat.sys
  let r : Couture.Route I J P.seat.sys P.seat.sys := fun _ _ => e.spec
  have silk := (W.silk_actual P.p P.e).of_emb P.turn
  have keyed : W.hall.Keyed look := silk.keyed d
  have real : Fuze.Real r b := Fuze.real_emb (fun _ _ => e) _
  have done : W.hall.Done d b (fun _ => look) r :=
    Hallway.fire W.foundryReady.on keyed (.of_forall fun _ => keyed)
      (Couture.Route.look_clear W.hall d real)
  refine ⟨W.hall.shift d b (fun _ => look) r,
    done.trivial (fun _ _ _ _ => rfl), done.ignited, ?_⟩
  have glow : W.hall.CanGlow look := ⟨silk.conductive d, keyed.key.shiny.toStaffed⟩
  have through (i) : o.Through (facet (b.over i) (r i)) (fun _ => o) := by
    intro c w
    apply tendsto_const_nhds.congr
    exact fun _ => (dist_self _).symm
  intro m n
  exact (done.radiate (o := fun _ => o) (q := fun _ => o)
    W.official glow (fun _ => glow) (.of_forall through) G m n).1

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
