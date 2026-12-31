module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ServiceCompose
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Library

/-! # Proof of the library interface -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {o : K.G.Retained}

variable [CanRate k] [HaveOmega k] [Points.HeightAPI k]

namespace StackService

variable (h : StackService m o)
include h

theorem printed : Printed _ (K.g.origin _) (K.full (K.ord 1)) m (m.xLeaf o) :=
  h.folio.small.printed h.composed

theorem book : StackBook m o where
  setup := h.setup
  ample := h.printed.ample h.folio h.orders.xOK.brackets h.orders.xOK.brackets
  unary := h.printed.unary h.folio.small h.spot
  turn z := by
    rw [← Kit.route_pullLegs]
    exact h.enabled.bridge_origin.transports h.folio.small h.folio.small h.printed h.printed _
  verse := h.printed.verse h.folio

end StackService
namespace CurveService

variable (h : CurveService m o)
include h

theorem printed : Printed _ (K.g.board true true _) (K.full (K.ord 1)) m (m.cLeaf o) :=
  h.folio.small.printed h.composed

theorem powerPrinted (P : Permission K.G.Z) :
    Printed _ (K.g.board true true _) (K.full (K.ord P.n)) m (m.powerLeaf o P) := by
  have : NeZero P.n := ⟨P.pos.ne'⟩
  exact (h.powerFolio P).small.printed (h.powerComposed P)

theorem power_sub {P Q : Permission K.G.Z} (f : P ⟶ Q) :
    (m.powerLeaf o Q).Transports (m.powerLeaf o P) (h.setup.powerSub true o f)
      ((K.H.pullLegs f.sub).restrictScalars ℝ) := by
  have : NeZero P.n := ⟨P.pos.ne'⟩
  have : NeZero Q.n := ⟨Q.pos.ne'⟩
  rw [← Kit.route_pullLegs]
  exact h.enabled.bridge_board.transports (h.powerFolio Q).small
    (h.powerFolio P).small (h.powerPrinted Q) (h.powerPrinted P) _

theorem proposal :
    K.g.CurveLeaves K.s o K.H (m.cLeaf o) (m.powerLeaf o) where
  setup := h.setup
  ample := h.printed.ample h.folio (h.orders.yOK ..).brackets (h.orders.yOK ..).brackets
  unary := h.printed.unary h.folio.small (h.spot _)
  turn z := by
    rw [← Kit.route_pullLegs]
    exact h.enabled.bridge_board.transports h.folio.small h.folio.small h.printed h.printed _
  powerAmple P := (h.powerPrinted P).ample (h.powerFolio P)
    (h.orders.powerOK ..).brackets (h.orders.powerOK ..).brackets
  powerSub := h.power_sub
  powerCoord P i := by
    have : NeZero P.n := ⟨P.pos.ne'⟩
    rw [← Kit.route_pullLegs]
    exact h.enabled.bridge_board.transports h.folio.small (h.powerFolio P).small
      h.printed (h.powerPrinted P) _
  one := by
    have io (P : Permission K.G.Z) : IsOrderedModule ℝ (P.Dvs K.G.Pt) := inferInstance
    have := io (.single _)
    rw [← Kit.route_id (K := K) (n := 1)]
    exact (bridge_id (n := 1) (.id _) _ _ _).transports h.folio.small
      (h.powerFolio (.single _)).small h.printed (h.powerPrinted (.single _)) _
  oneSymm := by
    rw [← Kit.route_id (K := K) (n := 1)]
    exact (bridge_id (n := 1) (.id _) _ _ _).transports (h.powerFolio (.single _)).small
      h.folio.small (h.powerPrinted (.single _)) h.printed _

theorem book : CurveBook m o where
  toCurveLeaves := h.proposal
  verse := h.printed.verse h.folio
  powerVerse P := by
    have : NeZero P.n := ⟨P.pos.ne'⟩
    exact (h.powerPrinted P).verse (h.powerFolio P)

end CurveService

theorem library : Library k where
  stack h := h.book
  curve h := h.book
  leaves {K _ m o} a h :=
    { stack := a.book.toStackLeaves
      curve := h.proposal
      direct := by
        rw [← Kit.route_id (K := K) (n := 1)]
        exact (bridge_id (K.g.enter true) (K.g.origin _) _ _).transports h.folio.small
          a.folio.small h.printed a.printed _ }

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
