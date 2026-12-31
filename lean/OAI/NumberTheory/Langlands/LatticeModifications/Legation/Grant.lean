module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Jump
public import OAI.NumberTheory.Langlands.LatticeModifications.CoutureDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.TiePull
import OAI.NumberTheory.Langlands.PassDown
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift
import OAI.NumberTheory.Langlands.LatticeModifications.MatureLot
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Allow

/-!
# Opening horizontal appointments

As for a single terrain (`../Solo/Donor/Passage`) but sharing horizontal
plans meeting all simultaneous demands.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open ArithmeticIntersections Arith Supply Solo Tender WireSys Couture _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [VelocityKit.{0}]
  {W : Palace S}
  {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Pack

variable {D : Type} (p : Pack W D)

/-- Each delegate receives through the cable to the actual station,
across any branch. -/
private lemma feeds [RankQuotients.{0}] (h : p.Sent) (d : D) (b : U.Branch V) :
    Feeds (((p.pulp d).route I J).drop b) b p.face (wallet p.row)
      (actual (p.donor d).out (fun _ => p.t d)) := by
  have r : ((p.pulp d).route I J).Real b :=
    Fuze.real_emb (fun _ _ => p.turn d) b
  have lim : Terrain.Climate V p.face (fun _ => p.t d) (p.t d) :=
    (h.2 d).fits.legal.climate (.of_forall fun _ => rfl)
  intro A z rate x y pays pass
  apply (pays.passage (((p.pulp d).route I J).pays b x) r.falls lim rate.toOn).mpr
  exact fun n => b.tendsto.eventually ((pass n).mono fun _ a => a d)

variable [Finite D] [W.Prepared] {c : Census}

private lemma ripe (e : W.Ecology c) (h : p.Sent) (U : UFrame I) :
    Ripe (wallet p.row) U p.face := by
  apply Hydra.ripe h.1
  intro d
  have lim : Terrain.Climate U p.face (fun _ => p.t d) (p.t d) :=
    (h.2 d).fits.legal.climate (.of_forall fun _ => rfl)
  have w := e.warranty (W := W) _ (p.donor d).strong (p.donor d).e (p.donor d).l
  exact (w.ripe lim (h.2 d).fits).supple.pull_emb (fun _ => p.turn d)

private lemma sent [RankQuotients.{0}] (e : W.Ecology c)
    (h : p.Sent) (d : D) : (p.pulp d).Viable where
  toFits := h.2 d
  can hd := can_of_ripe (p := wallet p.row) hd (fun _ => .of_forall fun _ => p.ripe e h _)
  passage b _ hd := passage_of_feeds
    (p := wallet p.row) (q := actual (p.donor d).out (fun _ => p.t d))
    (k := ((p.pulp d).route _ _).drop b)
    rfl rfl hd (fun _ => .of_forall fun _ => p.feeds h d _)

end Pack

theorem diplomatic [W.Prepared] [RankQuotients.{0}] [Dresser]
    {c : Census} (e : W.Ecology c) : Diplomatic W where
  viable p := p.sent e
  dress D turn := by
    have s := (W.silk_actual _ _).of_emb turn
    have := s.independent
    exact Dresser.make s.mass (W.official.transverse.hasTransverse _ s.mass)
      W.small (PackOn.cofinal _ W.rich)

theorem airport [Reamp.{0}] [Serre.Available.{0}] [RankQuotients.{0}] [TicketKit]
    [W.Equipped] [W.Installed] : Airport W where
  jumps P y := by
    have done {I} (U : UFrame I) : P.JumpDone y U := by
      have s := W.silk_actual P.p P.e
      exact W.done_horizontal (s.of_emb P.turn) s _ _ (Fuze.real_emb (fun _ _ => P.turn) _)
    exact ⟨done, fun U => (done U).ignited⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Legation
