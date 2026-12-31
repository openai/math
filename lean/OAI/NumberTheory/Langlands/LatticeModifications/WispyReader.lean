module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief.Primed
public import OAI.NumberTheory.Langlands.LatticeModifications.Multiplex
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PaidShow

/-!
# Viewing actual marker receipts

Explicit interpretation as Purchase measurements.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand

open AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WT
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [ReelBase R]
  [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
  [MarkActionLaws R.p R.k R.n R.E]
  [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
  {d : Dial S σ}
  {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {st : (A.alcove d).Stand P}
  {n : Seal.Mode} {D : ℕ}

lemma Cinema.price (h : Launch R) (a : A.WTReady) (v : d.Valid)
    (c : st.Cinema n D) (i : R.I) (j made chip Z) :
    (st.bounty n).price i j made Z chip =
      ∑ e ∈ Finset.Iic (S.profile i).dim,
        MvPolynomial.eval 0 (feature (Canvas.smooth _) ((charged R).sign A d i j e)
          (st.matinee n D Z) (MarkCH.act _ (made e) (MarkCH.std _ chip))) := by
  rw [Bounty.price_apply]
  exact Finset.sum_congr rfl fun e _ => Concrete.show_value h a v c i j e Z _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WT AG AG.Space
open scoped AG.Concrete LatticeModifications.Concrete

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {g : Rise P.l Unit}
  {z : g.Tags} {G : Face} {j : ℕ} {d : Diadem g} {k : Crown d} {c : Census}


lemma Brief.roomy (_h : P.Brief z G j k c) : Roomy d.A :=
  ⟨k.epoch.body, k.epoch.armed⟩

section state

variable [AG.Good (pt (P.l.roster Unit).k)]
  [MarkProper (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
  [ReelBase (P.l.roster Unit)]
  [(P.l.roster Unit).Valid] [ChowPointAPI (P.l.roster Unit).k] [ProperCancel (Space (P.l.roster Unit).k)]

lemma Brief.state (basis : Launch (P.l.roster Unit))
    (h : P.Brief z G j k c) (cover : P.CoversPanel G) (i : (P.l.roster Unit).I) (n) (b) :
    WTProgram.State d.A (P.gauge z G) i n b := by
  rw [Concrete.chosenProgram_eq]
  exact (basis.sound h.ready).state _ (h.valid cover) i n b

end state

variable [Serre.Available.{0}] [Payroll W]
  (prod : P.tape.Producer (W.fleet P.p) (c.emblem P.l))
  {H : ℝ} {h : 1 ≤ H} {e : Deck frame} {m : (P.script.theme Index).Records}

include prod

lemma Accredited.cinema (a : P.Accredited z G j k c h e m) (mode) :
    (P.badge z G j k h e m).stand.Cinema mode S.clock.totalDim := by
  let := a.ci
  exact (prod.in_range a.range).cinema a.admitted mode

variable [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
  [AG.Good (pt (P.l.roster Unit).k)]
  [MarkProper (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
  [ReelBase (P.l.roster Unit)]
  [(P.l.roster Unit).Valid] [ChowPointAPI (P.l.roster Unit).k] [ProperCancel (Space (P.l.roster Unit).k)]
  [MarkActionLaws (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]

lemma Accredited.price (basis : Launch (P.l.roster Unit))
    (a : P.Accredited z G j k c h e m) (cover : P.CoversPanel G)
    (i : (P.l.roster Unit).I) (n made chip mode Z) :
    (P.widthWage z G j k mode h e m).price i n made Z chip =
      ∑ b ∈ Finset.Iic ((g.shape g.base).profile i).dim,
        MvPolynomial.eval 0
          (feature (Canvas.smooth _) ((charged (P.l.roster Unit)).sign d.A (P.gauge z G) i n b)
            ((P.badge z G j k h e m).matinee mode Z)
            (MarkCH.act _ (made b) (MarkCH.std _ chip))) :=
  (a.cinema prod mode).price basis a.brief.ready (a.brief.valid cover) i n made chip Z


open _root_.CategoryTheory _root_.Filter _root_.Topology

variable [W.Installed] [Reamp.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {q : U.Branch V} {w : J → ℝ} {a : P.SeatPad U}

lemma Receipt.screening (basis : Launch (P.l.roster Unit))
    (brief : P.Brief z G j k c) (cover : P.CoversPanel G)
    (r : P.Receipt z G j k c q w a)
    (i : (P.l.roster Unit).I) (n made chip mode)
    {Z l} (id : (Catalog.family V (fun t => P.window P.pol G mode (w t))).bup.ob l ≅
      (P.direct P.pol (bareDepot W.bg.N.op mode) G q w a).h.obj Z) :
    ∃ incomes : J → ℂ,
      Tendsto (fun t => P.vol⁻¹ • incomes t) V.f
        (𝓝 ((P.rankWage z G j k mode q w a).price i n made Z chip)) ∧
      ∀ᶠ t in V.f, ∃ h : 1 ≤ w t,
        P.Accredited z G j k c h {(P.terminal P.pol).card} (P.terminal P.pol).data ∧
        let badge := P.badge z G j k h {(P.terminal P.pol).card} (P.terminal P.pol).data
        badge.stand.Cinema mode S.clock.totalDim ∧
        incomes t =
          ∑ b ∈ Finset.Iic ((g.shape g.base).profile i).dim,
            MvPolynomial.eval 0
              (feature (Canvas.smooth _)
                ((charged (P.l.roster Unit)).sign d.A (P.gauge z G) i n b)
                (badge.matinee mode (l.1 t))
                (MarkCH.act _ (made b) (MarkCH.std _ chip))) :=
  ⟨_, (r.recalls mode).price (fun e _ => brief.state basis cover i n e) made chip id,
    r.reads.mono fun t ht => ht.elim fun h ok =>
      ⟨h, ok.1, ok.1.cinema prod mode,
        (congrArg (fun p => Ordnance.ChartBook.Bounty.price (σ := G) p i n made (l.1 t) chip)
          (ok.2 mode)).trans (ok.1.price prod basis cover i n made chip mode _)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
