module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Salon

/-!
# Rank trace without subpurchases

This statement does not require all subplaques cleared at rank. For
activation we intend a "middle" reception, after the first crossing of
the journey.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel
open AG AG.Space
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  (W : Palace S) [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)

structure Mesa : Prop where
  trace {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
      {k : Crown d} {G : Face} {j : ℕ} {a : ℚ} {mode : Seal.Mode}
      {s : Salon g} {σ : s.L.Seal} {K : Set S.clock.Color} {f : S.FanMap}
      (E : P.Brief z G j k c) (panel : P.CoversPanel G)
      {I J : Type} {U : UFrame I} {V : UFrame J} {q : U.Branch V} {w}
      (far : q.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i)
      {o} (punch : P.Punch D r s.pantry K G j f o)
      (al : s.L.Aligned f σ)
      (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K)) (up : mode.up)
      [HaveLocale]
      [ChowBM (P.l.roster Unit).k] [Biv (AG.Space (P.l.roster Unit).k)] [Good (pt (P.l.roster Unit).k)]
      [Orientation (P.l.roster Unit).k]
      [MarkActionLaws (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
      [ChainOrientation (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
      [TileOrientation (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
      [WTProgram (P.l.roster Unit)]
      (amb : s.flare.Amber) (res : Oriel.Resonant s.flare (P.gauge z G))
      (bal : d.A.D.Balanced (P.l.trace Unit))
      {e} (he : e ≤ s.flare.base.profile.dim)
      (state : WTProgram.State d.A (P.gauge z G) s.flare.base.i s.flare.m e)
      {u : ((P.seat.years I).scene U G i.data).seed.Obj} (ord : Ordinary u)
      {y : ℚ} (hy : 0 ≤ y)
      (α : MarkCH d.A.D.wtRep s.flare.base.profile.word) :
    Oriel.gap (P.seat.years I) U (P.seat.dials I) (fun _ => S.clock.totalDim)
        mode G i.data u (brow (P.seat.lights o I) i.data y)
        ((P.rankWage z G j k mode q w i).income s.flare.base.i s.flare.m e α) =
      ribbon s.flare P.vol⁻¹ y * (P.l.trace Unit).mean bal (f.coin P.l)
        (MarkCH.echo d.A.D.wtRep
          (MarkCH.act d.A.D.wtRep
            (Corr.transpose (s.flare.made (s.flare.base.profile.dim - e))) α))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
