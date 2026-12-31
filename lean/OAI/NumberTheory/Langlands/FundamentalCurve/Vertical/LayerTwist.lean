module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Layer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.PerfectBip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.TwinLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps

/-!
# Taking any pair into a loss layer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

open Filter

theorem twist_bip {R : Arith} {C : Ac} (F : AF C R.B) {X Y : C}
    (L : Form (F.bundle X).gen) (M : Form (F.bundle Y).gen) (u : R.UnitForm) :
    u +ᵥ F.bipForm L M = F.bipForm (u +ᵥ L) (u +ᵥ M) := by
  rw [AF.bipForm, ← Form.vadd_reframe, Form.vadd_bip]
  rfl

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] (e : T.Active x) (r : T.Active y) (m : Move T x y)

variable {A e r m} [e.Valid] [r.Valid] [B.Valid] [T.Valid] [ActiveAPI]

theorem Layer.bip {L : Form (e.F.bundle X).gen} {M} {L' : Form (e.F.bundle Y).gen} {M'}
    (h : Layer A e r m L M) (k : Layer A e r m L' M') :
    Layer A e r m (e.F.bipForm L L') (r.F.bipForm M M') where
  left := bip_le _ h.left k.left
  right := bip_le _ h.right k.right
  twin := by
    intro w hw
    obtain ⟨p,a,b⟩ := h.twin hw
    obtain ⟨q,c,d⟩ := k.twin hw
    refine ⟨_, a.bip c h.left k.left, ?_⟩
    rw [bipShot,m.emb.app_inf,m.emb.app_pre,m.emb.app_pre]
    exact b.bip d h.right k.right

end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] {e : T.Active x} {r : T.Active y} (m : Move T x y)
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Unit] [e.Valid] [r.Valid] [LookAPI] [ActiveTapeAPI]
    (d : e.Diagonal) [d.Good] {c : r.Diagonal} [c.Good] (hc : c.Hinged (m.shift x))


include hc

theorem layer_loss (p : Pattern T x) (hp : p ≤ 0) (X : B.R.N) :
    Layer A e r m
      (witnessLine d p +ᵥ (e.F.bundle X).form)
      (witnessLine c (m.pat p) +ᵥ (r.F.bundle X).form) where
  left := by
    rw [witnessLine_nonpos d hp]
    exact Form.vadd_neg_le_self (pigment_le _ _) _
  right := by
    rw [witnessLine_nonpos c ((m.pat_mono hp).trans_eq m.pat_zero)]
    exact Form.vadd_neg_le_self (pigment_le _ _) _
  twin := twin_loss A m d hc X p hp

theorem layer_twist {ι : Type} (l : ι → Pattern T x) (E : LineExpr ι X) :
    ∀ᶠ p in atBot,
      Layer A e r m
        (witnessLine d p +ᵥ E.eval e.F.toAF (witnessLine d ∘ l))
        (witnessLine c (m.pat p) +ᵥ E.eval r.F.toAF (witnessLine c ∘ m.pat ∘ l)) := by
  induction E with
  | wire X =>
    filter_upwards [eventually_le_atBot 0] with p hp
    exact layer_loss A m d hc _ hp _
  | shift i E ih =>
    filter_upwards [(tendsto_atBot_add_const_right atBot (l i) tendsto_id).eventually ih]
      with p hp
    rw [witnessLine_add,add_vadd,m.pat_add,witnessLine_add,add_vadd] at hp
    exact hp
  | bip E G h k =>
    filter_upwards [h,k] with p hp kp
    rw [LineExpr.eval,LineExpr.eval,twist_bip,twist_bip]
    exact hp.bip kp
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
