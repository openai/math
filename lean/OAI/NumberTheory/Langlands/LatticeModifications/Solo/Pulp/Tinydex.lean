module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Lanes
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Ticket from rank into Finale

Issue a lane with records precisely those of the terminal.
Used with Dispatch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush
set_option autoImplicit false

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S} [W.Installed]

abbrev snap (P : Pulp W) [Payroll W] (b : Author.Album P.tape frame) : b.Snap where
  y := P.y
  t := P.t
  d := {(P.terminal P.pol).card}
  m := (P.terminal P.pol).data

variable [Reamp.{0}] [Serre.Available.{0}] [Desk W] {P : Pulp W}

lemma Viable.lane [Payroll W] (h : P.Viable) (b : Author.Album P.tape frame) :
    (P.snap b).Lane P.face ∧ (P.snap b).lastTempo = tempo := by
  have x := h.duty.actDeck_terminal le_rfl h.nonempty (e := 1) le_rfl
  refine ⟨⟨⟨_, ⟨h.fits, x.under, x.ok, fun _ => rfl⟩, le_rfl⟩, x.covers, x.ne⟩, ?_⟩
  exact congrArg Card.tempo (Finset.mem_singleton.mp (x.under.valid.last_mem x.under.nonempty))

lemma Viable.campaign (h : P.Viable) :
    tempo.Valid ∧ frame.CI ∧ ∃ i : P.SeatPad frame, (P.patch Index).Fits ⊤ P.face P.face i := by
  have d := h.duty
  exact ⟨d.tempo, d.tempo.ci, _, ((d.dawn frame).sunrise ⊤).landing le_rfl d.tempo 0⟩

lemma Viable.dispatch [Payroll W] [CableKit] [Theme.GrowLaw] [BareLaw]
    (h : P.Viable) (b : Author.Album P.tape frame)
    {I J : Type} {U : UFrame I} {V : UFrame J} (r : Author.Album.Spool P.tape frame V)
    (q : U.Branch V) (far : q.Far r.width)
    {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ P.face P.face i)
    (c : Seal.Mode) :
    let D := bareDepot W.bg.N.op c
    let z := P.film P.pol
    (D.hub (P.seat.years I) P.face i).Passport (r.finale P.face (P.snap b) c)
      (.id _) (P.toll P.face)
      (D.dispatch (P.step P.pol q r.width) (z.finalPatch (P.pose J))
        P.face P.face i (z.finalPad V P.face (P.pose J))) :=
  ((h.duty.finale far).shot h.nonempty fit).delivers.passport (bareLaw _ c)

end

lemma campaign_far {I : Type} (U : UFrame I) [U.CI] :
    ∃ (J : Type) (V : UFrame J) (b : U.Branch V) (w : J → ℝ),
      V.CI ∧ b.Far w ∧ ∀ j, 1 ≤ w j := by
  let V := U.bindConst frame
  refine ⟨_, V, .left U _, pawn ∘ Sigma.snd, ?_,
    .of_forall (fun _ => pawn_top), fun j => ?_⟩
  · dsimp only [V, UFrame.bindConst]
    infer_instance
  · show 1 ≤ (j.2.1.succ : ℝ)
    exact_mod_cast j.2.1.succ_pos

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
