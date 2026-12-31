module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PortBeacon.Beacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.ProbeGrid
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-! Forecast from a unary seed: plate identity from the jet law. -/

public noncomputable section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Grid

theorem send_gap {α X Y : Type} [Lattice X] [Lattice Y] [OrderTop X] [OrderTop Y]
    [Ranked X] [Ranked Y] (t : LatExpr α) (φ : X → Y) (ht : φ ⊤ = ⊤)
    (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y)
    (hr : ∀ x, rk (φ x) = rk x)
    {f : α → X} {g : α → Y} (h : ∀ a, φ (f a) = g a) :
    gap ⊤ (t.eval f) = gap ⊤ (t.eval g) := by
  have e := t.eval_rel (fun x y => φ x = y)
    (by rintro _ _ _ _ rfl rfl; exact hs ..) (by rintro _ _ _ _ rfl rfl; exact hi ..) h
  rw [gap, gap, top_inf_eq, top_inf_eq, ← e, ← ht, hr, hr]

theorem send_emb {α : Type} {C : Ac.{0}} [Tensor C] {X : C} {S T : WireSys C}
    (t : LatExpr α) (φ : S.Emb T) {f : α → S.pred X} {g : α → T.pred X}
    (h : ∀ a, φ (f a) = g a) : gap ⊤ (t.eval f) = gap ⊤ (t.eval g) :=
  send_gap t φ.app φ.app_top φ.app_sup φ.app_inf φ.rk_app h

end OAI.NumberTheory.Langlands.FundamentalCurve.Grid

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal



variable [RankQuotients.{0}] (γ : ReturnGerm B.P)

@[expose]
def unaryBeacon (T : Tower B) (γ : ReturnGerm B.P) : T.PortBeacon T.unary where
  ι := PIndex B.P
  ultra := γ.ultra
  read j := T.unaryPrimeRead j.2
  heat j := deltaPrime j.2.1
  pos _ := deltaPrime_positive _
  tail j := (γ.theta T.sample)⁻¹ * tauBack j.1
  k := .id _

variable {α β : Type}

namespace Atlas

@[expose]
def unaryPlate [T.Valid] (A : T.Atlas) [A.Valid] (V : Profile.Cell T.K) (s : ℝ) (w : NNReal)
    (h : α → T.unary.pred X) (v : β → T.unary.pred X) :
    Grid α β → T.unary.pred (X ⊗ₒ A.tapeWire w)
  | .row a => T.unary.ten.cyl _ (h a)
  | .col b => A.isTape.jet w (V.layer s) (v b)
  | .mark u => T.unary.ten.lcyl X (A.isTape.kernel w (V.layer s ⊓ V.layer u))

open JetLaw

private def encode (V : Profile.Cell T.K) (h : α → T.unary.pred X) (v : β → T.unary.pred X) :
    Grid α β → Input (B.R.ofN X) T.K
  | .row a => .fixed (T.D.sub.incl (h a))
  | .col b => .jet (T.D.sub.incl (v b))
  | .mark u => .step (V.layer u)

variable {V : Profile.Cell T.K} {s : ℝ} {w : NNReal}
    (t : LatExpr (Grid α β)) (h : α → T.unary.pred X) (v : β → T.unary.pred X)
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]

private theorem local_formula [LevelSourceAPI] [GermRankAPI] (hs : 0 ≤ s) (z) :
    density γ (V.layer s) t (fun i => (encode V h v i).localProbe T.sample γ) z =
    (V : Set _).indicator (fun z => (T.unaryBeacon γ).forecast z s t h v) z := by
  unfold density
  rw [V.coe_layer]
  unfold Set.indicator
  split_ifs with hz
  · rw [max_eq_left hs]
    symm
    apply Tendsto.limUnder_eq
    let k (n : ℝ) (a : β) := T.D.action.act (z * ((γ.theta T.sample)⁻¹ * tauBack n)) (v a)
    apply tendsto_colen γ (F := B.R.nInclT) T.D.sub.incl s (scale_pos z) h k t _
      (fun a => rfl)
    · intro a
      exact congrArg Probe.cut (funext fun n => by
        rw [mul_assoc]; exact ((Level.full (T := T)).eval_eq_act ..).symm.trans
          (T.D.eval_incl ..))
    · intro a
      exact ⟨V.layer a z * scale z, rfl, by
        rw [V.coe_layer, Set.indicator_of_mem hz, max_eq_left
          (mul_nonneg (le_max_right ..) (scale_pos z).le)]⟩
  · rw [zero_mul, colen]
    have := γ.subsingleton_cut (B.R.ofN X) (show (0:ℝ) ≤ 0 from le_rfl)
    rw [gap_eq_zero.mpr (Subsingleton.elim _ _).le, zero_div]

variable [WindowCore] (A : T.Atlas) [A.Valid]
open WireSys Ledger Jet

private def ambientPlate (V : Profile.Cell T.K) (s : ℝ) (w : NNReal) (a : Grid α β) :=
  (encode V h v a).globalCut (Port.tape.F A.label w) (V.layer s)
    (Jet.jet A.label T.sample .tape w (V.layer s) (B.R.ofN X))

omit [RankQuotients.{0}] in
private theorem incl_entry (hw : (V.layer s).mass = w) (a) :
    T.D.sub.incl (A.unaryPlate V s w h v a) = ambientPlate h v A V s w a := by
  cases a with
  | col b => exact A.isTape.inclPageJet hw.le (v b)
  | mark u => exact A.isTape.inclDen w (V.layer s ⊓ V.layer u) X
  | row a =>
    let p := A.isTape.page (V.layer s)
    have er : rk (p.K w) = 0 := (A.isTape.holds_page _ |>.rk_K hw.le).trans (by
      rw [hw, sub_self, mul_zero])
    have dn : p.den w X = ⊥ := by
      rw [Page.den, (eq_of_le_of_rk_ge bot_le (er.le.trans
        (T.unary.rk_nonneg _))).symm, TensorPP.lcyl_bot]
    have eq : T.D.sub.incl (p.den w X) = ⊥ := by rw [dn, RawPP.Hom.app_bot]
    rw [unaryPlate, Emb.app_cyl]
    apply (sup_bot_eq ..).symm.trans
    exact congrArg₂ (· ⊔ ·) (B.R.wires_cyl ..) (eq.symm.trans (A.isTape.inclDen ..))

theorem unary_sector [GermRankAPI] [JetLevelLawAPI] (hs : 0 ≤ s)
    (hw : (V.layer s).mass = w) :
    gap ⊤ (t.eval (A.unaryPlate V s w h v)) =
      A.tape.mult * ∫ z in V, (T.unaryBeacon γ).forecast z s t h v ∂kappa T.K := by
  apply (Grid.send_emb t T.D.sub.incl (incl_entry h v A hw)).trans
  have law := A.isTape.jetLaw γ (port := .tape) (f := V.layer s) (w := w) hw.le
    (B.R.neutral_ofN X) t (encode V h v)
  have ok (i) : (encode V h v i).OK T.sample := by
    cases i with
    | col b => exact Level.IsTape.wire_core (L := Level.full (T := T)) (X := X) (v b)
    | row | mark => trivial
  apply (law ok).trans
  congr 1
  rw [← integral_indicator V.measurableSet_coe]
  exact integral_congr_ae (Eventually.of_forall (local_formula γ t h v hs))

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
