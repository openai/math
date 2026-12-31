module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack
import OAI.NumberTheory.Langlands.PassDown
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift
import OAI.NumberTheory.Langlands.LatticeModifications.MatureLot

/-!
# Another sharing criterion

It suffices to find a common mature refinement for appointments (the number
of appointments needn't be finite a priori). Here is a pointwise form.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open ArithmeticIntersections Arith Supply Solo Tender WireSys Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {W : Palace S}

abbrev rowOf (P : Pulp W) : Row S P.seat.sys :=
  ⟨P.out, P.l, P.y, P.turn, P.t⟩

private abbrev route (P : Pulp W) (I J : Type) :
    Fuze (fun _ : I => P.seat.sys) (fun _ : J => P.out.sys) :=
  fun _ _ => P.turn.spec

variable [VelocityKit.{0}] [RankQuotients.{0}]

theorem viable (P : Pulp W) (q : Quote S P.seat.sys) (fit : P.Fits)
    (eq : P.ask.agenda = agenda q)
    (h : ∀ {I : Type} (U : UFrame I),
      Ripe (fun _ => q) U P.face ∧ Refines (fun _ => q) (fun _ => (rowOf P).toll) U P.face) :
    P.Viable := by

  have feeds {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) :
      Feeds ((route P I J).drop b) b P.face (fun _ => q) (actual P.out (fun _ => P.t)) := by
    have r : (route P I J).Real b := Fuze.real_emb (fun _ _ => P.turn) b
    have lim : Terrain.Climate V P.face (fun _ => P.t) P.t :=
      fit.fits.legal.climate (.of_forall fun _ => rfl)
    intro A z rate x y pays pass
    apply (pays.passage ((route P _ _).pays b x) r.falls lim rate.toOn).mpr
    exact fun n => b.tendsto.eventually ((h U).2 A z rate x pass n)
  have eq' (I : Type) : (P.patch I).agenda = agendas (fun _ => q) := funext fun _ => eq
  refine ⟨fit, ?_, ?_⟩
  · intro I U d hd
    rw [eq']
    exact can_of_ripe hd (fun _ => .of_forall fun _ => (h _).1)
  · intro I J U V b d hd
    exact passage_of_feeds (k := (route P I J).drop b) (q := actual P.out (fun _ => P.t))
      (eq' I) rfl hd (fun _ => .of_forall fun _ => feeds _)

end OAI.NumberTheory.Langlands.LatticeModifications.Legation
