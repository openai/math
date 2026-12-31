module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loss
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchFine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.AimRegular

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampAction

/-!
# Witnessing capacities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.Ambient] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Filter Topology Arith Bundle Panel

theorem cost_rat {R : Arith} [R.IsDense] [R.FormComplete]
    {A : R.Bundle} {x : A.Panel} (hx : x.Bound) {d : A.Cut} (hd : A.Rational d) :
    x.cost d = R.deg (A.sat d ⊔ x.sb).obj - R.deg x.sb.obj := by
  rw [cost, hx.widen_of_rat hd, rk_eq, rk_eq, sb_adjoin, sup_comm]

section

variable [r.e.Valid]

omit [A.Valid] [r.e.Valid] in
theorem rk_pan_sb (x : r.Pan X) : r.M.R.rk x.sb.obj = (duo T).mass X := by
  rw [r.M.mass_bundle, rank_eq_rk]
  exact (fiber_top_iff_rk ..).mp x.full

omit [A.Valid] in
theorem deg_pan_sb (x : r.Pan X) : r.M.R.deg x.sb.obj = -x.colen := by
  have h : (r.M.bundle X).deg = 0 := (r.e.neutral_bundle X).obj.deg
  rw [colen, h, zero_sub, neg_neg, rk_eq]

omit [A.Valid] in
theorem chi_pan (w : ℝ) (x : r.Pan X) :
    r.M.R.chi w x.sb.obj = w * (duo T).mass X - x.colen := by
  rw [Arith.chi, r.deg_pan_sb, r.rk_pan_sb]
  ring

theorem stamp_chi [r.Stamped] {w : NNReal} {p : Profile T.K} {x : r.Pan X}
    (hx : r.Fits p x) (hw : p.mass ≤ w) :
    rk (r.stamp w x) = r.M.R.chi w x.sb.obj := by
  rw [r.chi_pan, r.stamped.rank hw hx]

end

variable [r.M.R.IsDense] [r.M.R.FormComplete]
  {x : r.Pan X}

omit [A.Valid] in
theorem cost_pair (hx : x.Bound) {U}
    (k : (duo T).pred U) (d : (duo T).pred (U ⊗ₒ X)) :
    (r.M.cagePan k x).cost (r.M.cut d) =
      (x.cage (r.M.cut k)).cost (r.e.cut₂ d) := by
  have e := cost_move (r.M.mulObj U X) (hx.cage (r.M.cut k)) (r.e.cut₂ d)
  have h : r.M.cut d = (Bundle.map _ _ (r.M.mulObj U X).hom).push (r.e.cut₂ d) := by
    have q := r.e.mul_push_cut₂ d
    rw [r.e.mul_hom] at q
    exact q.symm
  rw [h]
  exact e

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [ActiveTapeAPI] [r.e.Valid]
  {w : NNReal}

variable (A) in
theorem drain_le [KernelAPI] {w : ℝ} (hw : 0 < w) :
    drain A ≤ A.label.source.focusing w 1 := by
  rw [A.isTape.source_good.regular.focusing_eq hw zero_lt_one]
  exact inf_le_left

omit [ActiveTapeAPI] in
private theorem torsion_quot {R : Arith} {A : R.Bundle} (x : A.Panel) :
    IsTorsion x.sb.quot := by
  have h := (torsion_coker_iff R x.sb.incl_monic).mpr ((A.fiber_top_iff_rk _).mp x.full)
  rwa [Sb.range_incl] at h

variable [KernelAPI] [r.Stamped] [HaveDiagLength]

theorem loss_shortfall (hw : 0 < (w : ℝ)) (hx : r.Woven x) (b : x.Bound) :
    ∀ᶠ f in drain A, r.loss r w f x x =
      r.e.shortfall A w.prop f x.sb (r.stamp w x) := by
  filter_upwards [((r.e.eventually_rational_kernel A w.prop 1).filter_mono
    (drain_le A hw))] with f hf
  let d := r.stamp w x
  have h := r.cost_pair b (r.gauze w f) d
  refine h.trans ?_
  rw [cost_rat (b.cage _) (r.e.rational₂ (r.stamp_const w hx)), b.sb_cage hf]
  rw [r.e.cut_kernel A w.prop f]
  rfl

variable [r.Leak r] {q : LieQuotient T.K} {p : Profile T.K}

theorem watches (hx : r.Paired r q ⊤ p x x) (hw : 0 < (w : ℝ)) :
    r.e.Watches A (drain A) w.prop x.sb (r.stamp w x) := by
  apply r.e.watches_of_fine A (r.stamp_const w hx.fits.woven) (torsion_quot x)
  intro ε hε
  have d := Leak.dry hx w hw
  filter_upwards [pos A, d.eventually_lt_const hε,
    r.loss_shortfall hw hx.fits.woven hx.fits.bound] with f m l h
  rw [h, div_lt_iff₀ m, mul_comm] at l
  exact l.le

variable [A.Unit] [(drain A).NeBot] [PenaltyAPI] [r.e.R.Ambient]

theorem rk_stamp_le (hx : r.Paired r q ⊤ p x x) (hw : 0 < (w : ℝ)) :
    rk (r.stamp w x) ≤ r.e.R.capacity w x.sb.obj := by
  have l := (r.watches hx hw).bound hw (drain_le A hw)
  rwa [Tower.Atlas.Unit.mult, one_mul] at l

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
