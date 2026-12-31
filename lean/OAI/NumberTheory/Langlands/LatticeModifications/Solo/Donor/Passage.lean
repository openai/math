module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Balance

import OAI.NumberTheory.Langlands.PassDown
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift

/-!
# Passing the arithmetic tests

For the single-donor appointment: the agenda specializes to itself, with
the years reindexed along the branch and the entries perturbed in the wire
system (`Pays.passage`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Tender WireSys Filter

variable [VelocityKit.{0}] [RankQuotients.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Donor

variable (D : Donor W)
  {y : ℕ → S.QuakeShape} {t : Terrain D.l y} {f : Face}

private abbrev ident : Fuze (fun _ : I => D.out.sys) (fun _ : J => D.out.sys) :=
  fun _ _ => (Emb.id _).spec

private lemma feeds_self (fit : Terrain.Fits f t) (b : U.Branch V) :
    Feeds (D.ident.drop b) b f (actual D.out (fun _ => t)) (actual D.out (fun _ => t)) := by
  have real : D.ident.Real b :=
    .of_forall fun i => crystal_emb _ (fun _ => Emb.id _)
  have lim : Terrain.Climate V f (fun _ => t) t :=
    fit.legal.climate (.of_forall fun _ => rfl)
  intro A z rate x y pays pass
  apply (pays.passage (D.ident.pays b x) real.falls lim rate.toOn).mpr
  exact fun n => b.tendsto.eventually (pass n)

lemma single_viable (d : D.Suit) {s : Schedule S.clock} {r : S.Leg → ℝ}
    (fit : (D.single d f t s r).Fits)
    (can : ∀ {K : Type} {U : UFrame K} {e : Deck U},
      e.Under f → Agenda.Can (agendas (actual D.out (fun _ => t))) e) :
    (D.single d f t s r).Viable where
  toFits := fit
  can h := can h
  passage b _ h := passage_of_feeds
    (p := actual D.out (fun _ => t)) (q := actual D.out (fun _ => t))
    (k := D.ident.drop b) rfl rfl h
    (fun _ => .of_forall fun _ => D.feeds_self fit.fits _)


theorem selfService [W.Installed] [W.Equipped] [Dresser] (pol : D.act.Polished)
    (warm : (D.act.plate pol W.shop D.l).Warm (W.bg.fuel S)) :
    D.SelfService where
  suit := D.suit
  single _ _ _ _ _ _ fit := D.single_viable _ fit (by
    intro K U e h
    have a := fit.fits.const U
    have hearth := warm.hearth a.season (e := fun _ => 1) (.of_forall fun _ => le_rfl)
    exact hearth.can h (fun _ _ => a.seasonIn _))

end Donor
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
