module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelaySpan
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeRotate
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRule
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeAct

/-! Generic prior shift: arrow, rectangle descent, jet preservation. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l} (k : PriorKit hl)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

lemma tight_split (g : Profile L.K) :
    Split L.unary.toRawPP (hl.tight g ◁ₐ k.β) (hl.backside g.tightWidth g k.K) where
  ker := by
    have le : g.mass ≤ g.tightWidth := le_rfl
    rw [← hl.backside_pre le, k.split.ker, hl.backside_bot le,
      hl.tight_kernel, L.unary.ten.cyl_bot]
  fills := hl.backside_fill le_rfl _ k.split.fills

lemma arrow (q : Nat.Primes) (f g : Profile L.K) :
    IsArrow L.unary.toRawPP (k.shift q f g) :=
  relay_arrow _ _ (lcyl_compl _ k.compl _) (k.tight_split g)

lemma invariance (q : Nat.Primes) (f : Profile L.K)
    (a : L.K) (hg : g.right (1,a) = g) :
    L.D.action.act (1,a) (k.shift q f g) = k.shift q f g := by
  rw [shift, relation, relay_hom, WireSys.Emb.app_lcyl, WireSys.Emb.app_lcyl,
    (k.inv a).1, (k.inv a).2, backside, (L.D.action.act _).app_map,
    hl.jet_action (show g.mass ≤ g.tightWidth from le_rfl), hg]

variable {k}

lemma descends (h : k.Fits f g) {w : NNReal} (hw : g.mass ≤ w)
    (r : Mor X (hl.wire w)) (x : L.unary.pred X)
    (hr : L.unary.map r x ≤ hl.kernel w f) :
    L.unary.image (k.relation w r g) (L.unary.ten.cyl k.E x) ≤
      L.unary.ten.cyl k.E (hl.kernel w g) := by
  apply rule L.unary k.compl hr
  rw [sup_eq_left.mpr (h.rect hw), ← hl.backside_pre hw, k.split.ker,
    hl.backside_bot hw]

lemma jet_action_aux (h : k.Fits f g) {w : NNReal} (hw : g.mass ≤ w)
    (x : L.unary.pred X) :
    L.unary.ten.rect (hl.jet w f x) k.P ≤
      L.unary.pre (tAssoc _ _ _).hom (L.unary.ten.lcyl X (hl.backside w g k.K)) ⊔
      L.unary.ten.cyl _ (hl.jet w g x) := by
  have e : hl.jet w g x ⊔ L.unary.ten.lcyl X (hl.kernel w f) = hl.jet w f x :=
    hl.page_restrict h.le hw x
  rw [← e, sup_rect]
  refine sup_le (le_sup_of_le_right (L.unary.ten.rect_le_cyl ..)) (le_sup_of_le_left ?_)
  rw [← L.unary.map_le_iff, rect_associate]
  exact L.unary.ten.lcyl_mono X (h.rect hw)

lemma carries (h : k.Fits f g) (hq : q ∈ t.uses) (x : L.unary.pred X) :
    L.unary.image (relL L.unary X (k.shift q f g)) (hl.jetR f x k.E) ≤ hl.jetR g x k.E := by
  have hw : g.mass ≤ g.tightWidth := le_rfl
  have hr : L.unary.map (X ◁ₐ hl.rad q f.tightWidth g.tightWidth) (hl.jet f.tightWidth f x)
      ≤ hl.jet g.tightWidth f x :=
    (hl.holds_page f).carry le_rfl (Profile.mass_le_mass h.le) hq x
  apply spectator_rule L.unary k.compl hr
  exact (L.unary.pre_mono _ (sup_le le_sup_left (jet_action_aux h hw x))).trans
    (hl.twist_strip hw k.split x).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
