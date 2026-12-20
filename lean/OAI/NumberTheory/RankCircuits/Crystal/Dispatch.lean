/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Carpool
public import OAI.NumberTheory.RankCircuits.Lens.DepthFactor
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

variable {s : Slot} (l : Low s)
include l

lemma over_low {p} (hp : z.Stop s p) (X Y) :
    ((z.main.poolLowCut hp).map X).over ((z.main.poolLowCut hp).map Y) ≤
    (z.main.lensObj .lo s hiSlot p).dim *
      (z.main.G.res (HitSide.lo.depthFactor s hiSlot) * X.over Y) := by
  rw [← mul_assoc, mul_comm _ (z.main.G.res _), ← (z.poolCross l).depth_eq hp]
  layer t
  exact (z.poolCross l).low_lip hp _ _

private lemma warmup :
    gS.Tiny (((z.main.G.res (HitSide.lo.depthFactor s hiSlot)) *
      (z.stageView s).unit).val - 1) := by
  rw [z.unit_stageView (by trop), ← Scale.res_mul]
  · rtrop [HitSide.depthFactor_mu s hiSlot,pool_error l]
  · trop [(z.poolCross l).reads.depthFactor_mod]
  · trop

private lemma boost {x a} (h : (z.stageView s).Reads x a)
    {b : gS.R} (lt : a < b) :
    z.main.G.res (HitSide.lo.depthFactor s hiSlot) * x ≤ z.main.G.res b.val := by
  have g := h.mul (b := 1) (y := z.main.G.res (HitSide.lo.depthFactor s hiSlot) *
      (z.stageView s).unit) (by simpa using z.warmup l)
  rw [one_mul, Arena.Obj.reads_iff, Chart.rel, mul_right_comm,
    mul_div_cancel_right₀ _ (z.stageView s).pos.ne'] at g
  rtrop

omit l in
private lemma rev {x a} (h : (z.Pool s).Reads x a)
    {b : gS.R} (e : x ≤ (z.Pool s).unit * z.main.G.res b.val) : a ≤ b := by
  rw [mul_comm, ← div_le_iff₀ (z.Pool s).pos] at e
  rtrop [h,(z.Pool s).le]

variable [PlaceAPI]
variable {x y : (z.stageView s).Pt} {x' y' : (z.Pool s).Pt}
open Tally
variable {u : Roving z.E} {c : gS.R}

private lemma dispatch_zero (hx : z.Carpool x x') (hy : z.Carpool y y')
    (hu : z.Street s u) (hc : 0 ≤ c)
    (paid : ∀ p, z.Stop s p → ∃ A B, Seal p u A B ∧
      (z.stageOp s A x).owe (z.stageOp s B y) 0 ≤ c) :
    (z.poolOp s u x').owe y' 0 ≤ c := by
  obtain ⟨X,r,t⟩ := hx
  obtain ⟨Y,r',t'⟩ := hy
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  have b0 : 0 ≤ z.main.G.res b.val := by rtrop
  apply rev z ((t.act (z.main.convoy s hiSlot (z.mobile u))).over t')
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (z.main.pool s hiSlot).dim_le_volumeUnit b0)
  rw [z.fareOver_sum, Station.pool, Obj.dim_pi (hA := ?_)]
  on_goal 2 => legal
  unfold fareOver
  focus_sum
  intro i
  have hp := z.main.mem_hits_ival i
  obtain ⟨A,B,g,e⟩ := paid _ hp
  rw [← fareOver, z.fareOver_seal l hp X Y (hu _ hp) g]
  exact (z.over_low l hp _ _).trans (mul_le_mul_of_nonneg_left
    (boost z l ((r.act _).over (r'.act _)) (e.trans_lt hb)) (Obj.dim_nonneg _))

/-- Pool coupon lemma. Stop-dependent seals. -/
lemma dispatch {a} (hx : z.Carpool x x') (hy : z.Carpool y y')
    (hu : z.Street s u) (hc : 0 ≤ c)
    (paid : ∀ p, z.Stop s p → ∃ A B, Seal p u A B ∧
      (z.stageOp s A x).owe (z.stageOp s B y) a ≤ c) :
    (z.poolOp s u x').owe y' a ≤ c := by
  rw [← zero_add a,← Arena.Pt.owe_shift, ← Arena.Obj.Iso.map_shift]
  refine dispatch_zero z l (hx.shift a) hy hu hc fun p hp => ?_
  obtain ⟨A,B,g,e⟩ := paid p hp
  refine ⟨A,B,g,?_⟩
  rwa [Arena.Obj.Iso.map_shift,Arena.Pt.owe_shift,zero_add]

end OAI.NumberTheory.RankCircuits.Archive
