module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightProj
public import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic

/-! Exact PP laws and flipped jets. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

def backside (w : NNReal) (f : Profile L.K) (x : L.unary.pred X) :
    L.unary.pred (hl.wire w ⊗ₒ X) :=
  L.unary.map (tBraid _ _).hom (hl.jet w f x)

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

variable (hf : f.mass ≤ w)
include hf

lemma jet_pre (b : Mor X Y) (y : L.unary.pred Y) :
    hl.jet w f (L.unary.pre b y) = L.unary.pre (b ▷ₐ hl.wire w) (hl.jet w f y) := by
  apply L.D.sub.incl.injective
  rw [hl.onWires.incl_jet hf, inclPre, inclPre, generic_right, hl.onWires.incl_jet hf]
  exact hl.generic.pull (port := .tape) hf (wire_core y) X.property
    (Bundle.integral_map (B.R.ofN X) (B.R.ofN Y) b)

lemma jet_sup (x y : L.unary.pred X) :
    hl.jet w f (x ⊔ y) = hl.jet w f x ⊔ hl.jet w f y := by
  apply L.D.sub.incl.injective
  simp only [L.D.sub.incl.app_sup, hl.onWires.incl_jet hf]
  exact hl.generic.sup (port := .tape) hf (wire_core x) (wire_core y)

lemma jet_map (b : Mor X Y) (x : L.unary.pred X) :
    hl.jet w f (L.unary.map b x) = L.unary.map (b ▷ₐ hl.wire w) (hl.jet w f x) ⊔
      (hl.page f).den w Y := by
  apply L.D.sub.incl.injective
  rw [hl.onWires.incl_jet hf, inclMap, L.D.sub.incl.app_sup, inclMap,
    generic_right, hl.onWires.incl_jet hf, hl.inclDen]
  exact hl.generic.push (port := .tape) hf (wire_core x) Y.property
    (Bundle.integral_map (B.R.ofN X) (B.R.ofN Y) b)

lemma jet_iso (e : IsoA X Y) (x : L.unary.pred X) :
    hl.jet w f (L.unary.map e.hom x) =
      L.unary.map (e.hom ▷ₐ hl.wire w) (hl.jet w f x) := by
  rw [L.unary.map_hom, hl.jet_pre hf]
  exact (L.unary.map_hom ((tRight _).iso e) _).symm

lemma backside_pre (b : Mor X Y) (y : L.unary.pred Y) :
    hl.backside w f (L.unary.pre b y) =
      L.unary.pre (hl.wire w ◁ₐ b) (hl.backside w f y) := by
  rw [backside, hl.jet_pre hf]
  exact L.unary.map_hom_pre _ _ (tBraid_nat ..) _

lemma backside_bot (X) :
    hl.backside w f (⊥ : L.unary.pred X) = L.unary.ten.cyl X (hl.kernel w f) := by
  change L.unary.map _ ((hl.page f).jet _ _) = _
  rw [(hl.holds_page f).bot hf]
  exact L.unary.ten.braid_lcyl ..

lemma backside_fill (b : Mor X Y) {y : L.unary.pred Y} (hb : y ⊔ L.unary.map b ⊤ = ⊤) :
    hl.backside w f y ⊔ L.unary.map (hl.wire w ◁ₐ b) ⊤ = ⊤ := by
  have H := hl.holds_page f
  have t (Z) : hl.jet w f (⊤ : L.unary.pred Z) = ⊤ := H.top hf
  have e := congrArg (hl.jet w f) hb
  rw [hl.jet_sup hf, hl.jet_map hf, t, t, sup_comm (L.unary.map _ _), ← sup_assoc,
    sup_eq_left.mpr (show _ ≤ hl.jet w f y from H.den_le hf y)] at e
  replace e := congrArg (L.unary.map (tBraid _ _).hom) e
  rw [L.unary.map_sup, ← L.unary.map_seq, tBraid_nat, L.unary.map_seq,
    L.unary.map_hom_top, L.unary.map_hom_top] at e
  exact e

lemma backside_sends (hu : w ≤ u) (hp : p ∈ t.uses)
    (hg : g ≤ f) (x : L.unary.pred X) :
    L.unary.map (hl.rad p w u ▷ₐ X) (hl.backside w f x) ≤ hl.backside u g x := by
  rw [backside, ← L.unary.map_seq, ← tBraid_nat, L.unary.map_seq]
  apply L.unary.map_mono
  exact ((hl.holds_page f).carry hf hu hp x).trans
    (le_sup_left.trans (hl.page_restrict hg (hf.trans hu) x).le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
