module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActivePage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcBuilder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeGrades

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Active

attribute [local instance] Active.tower_valid Realization.atlas_valid
variable (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

variable {w u : NNReal} {f : Profile T.K}
open Ledger WireSys


theorem book : Atlas.Book y (e.leaf A) where
  holds := e.holds_leaf A
  travels := e.travel_leaf A
  kernel _ _ := rfl
  restrict h hf := e.restrict_leaf A h hf

theorem jet_leaf (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    A.jet y w f x = (e.leaf A f).jet w x :=
  (e.book A).eq hf x

theorem lift_jet (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    e.liftUnary.pair X (A.tapeWire w) (A.jet y w f x) =
      (e.overTape A).jet w f (e.liftUnary x) := by
  rw [e.jet_leaf A hf]
  exact e.lift_leaf A hf x

omit [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
theorem lift_act (x : (T.prod J).pred X) (z) :
    e.liftUnary (T.actAt y z x) = e.canopy.D.action.act z (e.liftUnary x) := by
  apply e.canopy.D.sub.incl.injective
  rw [← e.canopy.D.eval_incl,liftUnary_incl,liftUnary_incl]
  exact e.equivariant z x

variable {a b : Profile T.K}

theorem lift_vertical_den (a : Profile T.K) (w X) :
    e.liftUnary.pair X (A.tapeWire w) ((A.vertical y).den w a X) =
      (e.overTape A).tapeArc.den w a (e.port X) := by
  rw [Arc.den,Arc.den,(e.book A).valid.kernel,(e.overTape A).tapeArc_kernel,
    EmbOver.pair_lcyl,lift_kernel]

theorem lift_vertical_gCut (hb : b.mass ≤ w) (x : (T.prod J).pred X) :
    e.liftUnary.pair X (A.tapeWire w) ((A.vertical y).gCut w a b x) =
      (e.overTape A).tapeArc.gCut w a b (e.liftUnary x) := by
  rw [Arc.gCut, Arc.gCut, InfHomClass.map_inf, (e.overTape A).tapeArc_wCut, lift_vertical_den]
  exact congrArg₂ (· ⊓ ·) (e.lift_jet A hb x) rfl

theorem lift_vertical_capsule (x : (T.prod J).pred X) :
    e.liftUnary.pair X (A.tapeWire w) ((A.vertical y).capsule w a b x) =
      (e.overTape A).tapeArc.capsule w a b (e.liftUnary x) := by
  rw [Arc.capsule,Arc.capsule,SupHomClass.map_sup,InfHomClass.map_inf,
    lift_vertical_den,lift_vertical_den,EmbOver.pair_cyl]
  rfl

include e

theorem vertical_exact (hab : a ≤ b) (hb : b.mass ≤ w) :
    A.JetExact (A.vertical y) w a b where
  inf x z := by
    apply e.liftUnary.pair_inj
    simp only [InfHomClass.map_inf,e.lift_vertical_gCut A hb,e.liftUnary.app_inf]
    exact (e.overTape A).gCut_inf hab hb _ _
  sup x z := by
    apply e.liftUnary.pair_inj
    simp only [SupHomClass.map_sup,e.lift_vertical_gCut A hb,e.liftUnary.app_sup]
    exact (e.overTape A).gCut_sup hab hb _ _
  map u x := by
    apply e.liftUnary.pair_inj
    rw [e.lift_vertical_gCut A hb, e.liftUnary.app_map, SupHomClass.map_sup,
      lift_vertical_den, EmbOver.pair_map_r, e.lift_vertical_gCut A hb]
    exact (e.overTape A).gCut_map hab hb _ _
  pre u x := by
    apply e.liftUnary.pair_inj
    rw [e.lift_vertical_gCut A hb, e.liftUnary.app_pre, InfHomClass.map_inf,
      lift_vertical_den, EmbOver.pair_pre_r, e.lift_vertical_gCut A hb]
    exact (e.overTape A).gCut_pre hab hb _ _

theorem vertical_thin_piece (x : (T.prod J).pred X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : T.Z), ∃ c > (0 : ℝ), ∀ {w : NNReal} {a b : Profile T.K}, a ≤ b →
      b.mass ≤ w → ∀ z, (b-a).Thin U c z →
      dist ((A.vertical y).gCut w a b x)
        ((A.vertical y).capsule w a b (T.actAt y z x)) ≤
      A.tape.mult * (b-a).mass * ε := by
  obtain ⟨U,hU,c,hc,k⟩ := (e.overTape A).tape_thin (e.liftUnary x) hε
  refine ⟨U,hU,c,hc, ?_⟩
  intro w a b h hb z hz
  rw [← (e.liftUnary.pair_iso X (A.tapeWire w)).dist_eq, e.lift_vertical_gCut A hb,
    lift_vertical_capsule,lift_act]
  exact k h hb z hz

end Active

namespace Atlas
variable (A : T.Atlas) [A.Valid] (y : J)

theorem vertical_valid : A.JetArc y y (A.vertical y) :=
  ((T.active y).book A).valid

theorem vertical_book : Book y (A.page y y) :=
  (A.vertical_valid y).book
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
