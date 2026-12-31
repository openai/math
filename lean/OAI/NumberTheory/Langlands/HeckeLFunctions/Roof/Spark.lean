module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Born
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Square
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mirror
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse.Bounded.PulseLoss
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Loss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagGraph
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArrowBasic

/-!
# Pole relaxation and loss in a mirror

We use an active realization reading a fan of pure-time poses. The insertion
theorem identifies the placement of the generic graph there with the limit via
the arithmetic passage. The degree bound is by relaxation along that passage,
and loss-square-zero follows by the loss truncation theorem.

Neither conclusion will require adopting this active realization as the final
faithful realization of the vertical category; see `Shine`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower TimeGroup Filter _root_.Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {n : ℕ} {M : Mosaic T n} {C : Fan.Chart T n} {i : Fin n} {X Y : B.R.N}

theorem lossHeight (f : B.R.view.A X Y) :
    B.arrowHeight f = B.R.deg (loss (B.R.ofN X) (B.R.ofN Y) (B.R.ng.map f)) := by
  erw [Base.arrowHeight, loss_deg, (B.R.neutral_ofNG _).deg, zero_sub, neg_neg]
  rfl

namespace Mass
variable (G : Type) [Group G] (j : Fin n)

abbrev sum (a : Fin n → TimeGroup G) := ∑ k, scale (a k)

theorem limit : Tendsto (fun m => sum G (Fan.pose G j m)) atTop (𝓝 1) := by
  suffices Tendsto (fun m => sum G (Fan.pose G j m)) atTop (𝓝 (∑ k, if k = j then (1:ℝ) else 0)) by
    simpa
  apply tendsto_finsetSum
  intro k _
  split
  · subst k; simp [Fan.here]
  · exact Real.tendsto_exp_atBot.comp (Fan.early G j ‹_›)

theorem peaked (m) (b : ℝ) : b * sum G (Fan.pose G j m) ≤ |b| * n := by
  refine mul_le_mul (le_abs_self _) ?_ (Finset.sum_nonneg (fun _ _ => (scale_pos _).le)) (abs_nonneg _)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => Fan.bound G j m k)
end Mass

variable [SecondCountableTopology T.K] {L : T.Level}

theorem horizontalHeight {g} (hg : (L.wire X).Rat (L.wire Y) g) :
    L.wires.height (L.liftArrow g) = L.H.deg (loss (L.wire X) (L.wire Y) g) :=
  (lossHeight (X := X) (Y := Y) _).trans (height_eq (L.horiz false).realize hg)

theorem graphHeight {f : B.R.view.A X Y} (hf : L.wires.rat f) :
    B.R.wireDeg (B.R.view.graph f) = ↑(-L.wires.height f) := by
  rw [wireDeg, view_graph]
  obtain ⟨g,hg,rfl⟩ := hf
  change _ = (↑(-B.arrowHeight (L.liftArrow g)) : EReal)
  erw [Base.arrowHeight, neg_neg]
  exact ((L.horiz false).realize.rat_arrow g hg).d_graph

def Growth (t : Pose L n → B.R.view.A X Y) (b : ℝ) : Prop :=
  ∀ a, L.wires.height (t a) ≤ b * ∑ j, scale (a j)

namespace Morning

variable (s : Morning L) (m : Fan.Mirror T i)
  {t : Pose L n → B.R.view.A X Y} (ht : Born L t)
  {f : M.S.A X Y} (h : Runs M C L t f)

include s ht h

set_option backward.isDefEq.respectTransparency.types false in
/-- The secant comparison gives the limit graph in the active realization. -/
theorem read :
    (m.d.bridge (B.R.ofN (bip X Y))).Cut
      (fun l => B.R.view.graph (t (Fan.pose L.K i l))) (m.e.cut (M.graph f)) := by
  let r (l) : T.unary.pred (bip X Y) := ⟨_,s.enters ((s.compatibility ht).strict (Fan.pose L.K i l)).rat⟩
  refine m.reads.cut (C.sec i) (r := r) ?_
  exact C.sub.incl.app_inj.mp (h.fan i).symm

/-- Independence across mosaics and charts. -/
theorem independent [B.Valid] [T.Valid] [InsertionAPI] {M' : Mosaic T n} {C' : Fan.Chart T n}
    {g : M'.S.A X Y} (k : Runs M' C' L t g) :
    M.graph f = M'.graph g := by
  obtain ⟨m⟩ := Fan.Mirror.exists_mirror (T := T) C.inhabited.some
  exact m.e.emb.app_inj.mp ((s.read m ht h).unique (s.read m ht k))

variable {b : ℝ} (g : Growth t b)
include g

set_option backward.isDefEq.respectTransparency.types false in
theorem bound [B.Valid] [T.Valid] [ActiveAPI] [InsertionAPI] (i : Fin n) :
    (↑(-b) : EReal) ≤ T.d i (M.graph f) := by
  obtain ⟨m⟩ := Fan.Mirror.exists_mirror (T := T) i
  have w : Tendsto (fun l => (↑(-(b * Mass.sum L.K (Fan.pose L.K i l))) : EReal))
      UFrame.omega.f (𝓝 (↑(-b) : EReal)) := by
    have w := ((Mass.limit L.K i).mono_left UFrame.omega_le_atTop).const_mul b
    rw [mul_one] at w
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp w.neg
  rw [← m.e.d_cut]
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  apply le_of_tendsto w
  filter_upwards [(s.read m ht h).eventually_lt hc] with l hl
  exact (EReal.coe_le_coe_iff.mpr (neg_le_neg (g _))).trans
    ((graphHeight ((s.compatibility ht).strict _).rat).symm.trans_lt hl).le

set_option backward.isDefEq.respectTransparency.types false in
theorem square [B.Valid] [HavePointCore] [GoodModelAPI] :
    IsZeroA (M.loss m.e f ⊗ₒ M.loss m.e f) := by
  have k := (s.compatibility ht).strict
  let P : Truncation.Pulse m.r.p :=
    { X := fun _ => B.R.ofN X
      Y := fun _ => B.R.ofN Y
      A := (M.paint m.e).bundle X
      B := (M.paint m.e).bundle Y
      x := m.d.bridge _
      y := m.d.bridge _
      f := fun l => B.R.ng.map (t (Fan.pose L.K i l))
      g := (M.paint m.e).arr f }
  have := s.scores
  suffices w : P.Bounded from w.tensor_loss w
    (Eventually.of_forall fun _ => Detection.loss L (k _) (k _))
  refine ⟨fun _ => B.R.neutral_ofN X, ⟨-(|b| * n), fun l => ?_⟩, ?_⟩
  · have w := graphHeight (k (Fan.pose L.K i l)).rat
    rw [wireDeg, view_graph] at w
    exact (EReal.coe_le_coe_iff.mpr (neg_le_neg ((g _).trans (Mass.peaked ..)))).trans_eq w.symm
  · refine m.d.graph_wire B.R.nIncl (f := P.f) (g := (M.paint m.e).arr f) ?_
    erw [← (M.paint m.e).graph f]
    exact s.read m ht h

end Morning
end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
