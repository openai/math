module

public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.IsSylv.SylvRealize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalReading
import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthSylv
import OAI.NumberTheory.Langlands.SylvBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.LawWire
import OAI.NumberTheory.Langlands.FundamentalCurve.Joint
import OAI.NumberTheory.Langlands.Ratio
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsAction

/-!
# Peaks of row sets of actions satisfy the point laws

We apply to:

* torsion size (on the whole torsion category);
* any point functor: its action on the target, with normalized row set a singleton;
* evaluation length on local torsion; the initial slope is the greatest element.

Combined with the converse to the point laws, this gives compactness, lexicographic
points and evaluation points.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Point Set Filter Topology
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Abel C]

theorem IsReading.sylv {a : C → ℝ} (h : IsReading a) : IsSylv (rkArrow a) := by
  obtain ⟨D,_,F,l,hf,rfl⟩ := h
  convert l.isSylv.precomp F using 1
  funext X Y f
  exact (l.rk_map_right hf f).symm

theorem IsProbe.probeLaw {p : R.C → ℝ} (h : IsProbe p 1) : ProbeLaw p where
  sylv := h.read.sylv
  bundle X _ := (h.bundle X).trans (one_mul _)
  epic _ := h.read.rk_epic
  right _ _ hf hg := eq_sub_of_add_eq (h.read.rk_add hf hg)

variable (S : ActionA C R.C) (l : Length C ℝ)

/-- Normalized row of the action at an object. -/
def actRow (M : C) (X : R.C) : ℝ :=
  l (S M X) / l M

def actRows : Set (R.C → ℝ) :=
  closure (range (fun M : {M // 0 < l M} => actRow S l M.val))

theorem row_mem {M : C} (h : 0 < l M) : actRow S l M ∈ actRows S l :=
  subset_closure (s := range _) ⟨⟨M,h⟩,rfl⟩

theorem rows_subset {K : Set (R.C → ℝ)} (c : IsClosed K)
    (h : ∀ M, 0 < l M → actRow S l M ∈ K) : actRows S l ⊆ K :=
  closure_minimal (by rintro _ ⟨⟨M,hM⟩,rfl⟩; exact h M hM) c

structure ActRows : Prop where
  left (M) : (S.left M).RightExact
  right (X) : (S.right X).RightExact
  scale (M X) [IsBundle X] : l (S M X) = l M * R.rk X

namespace ActRows

variable {S l} {p : R.C → ℝ} (h : ActRows S l)
include h

theorem row (M : C) (hp : 0 < l M) : IsProbe (actRow S l M) 1 :=
  (show IsProbe _ _ from ⟨isReading l (h.left M), h.scale M⟩).div hp

theorem rows : actRows S l ⊆ {p | ProbeLaw p} :=
  rows_subset S l (ProbeLaw.closed R) fun M hp => (h.row M hp).probeLaw

theorem compact : IsCompact (actRows S l) :=
  (ProbeLaw.compact R).of_isClosed_subset isClosed_closure h.rows

theorem law (hp : IsPeak (actRows S l) p) : Law p := by
  have hg : ProbeLaw p := h.rows hp.mem
  obtain ⟨U,hu⟩ := ultra_of_mem_closure_range hp.mem
  let w (i : {M // 0 < l M}) := (l i.val)⁻¹
  have a : PeakAction U w S l p Subtype.val := {
    weight := fun i => inv_nonneg.mpr i.2.le
    left := h.left
    right := h.right
    scale := h.scale
    norm := hg.bundle
    peak := ⟨_, h.compact, hp, fun _ hm => row_mem _ _ hm⟩
    limit := fun X => (tendsto_pi_nhds.mp hu X).congr fun _ => div_eq_inv_mul .. }
  exact a.law hg

end ActRows

theorem ratioSet_core {l : R.C → ℝ} (hl : IsTorsionSize l) :
    IsCompact (ratioSet l) ∧ ∀ {p}, IsPeak (ratioSet l) p → Law p := by
  have e : ratioSet l = actRows R.torsAction hl.torsLength := by
    refine congrArg closure (Subset.antisymm ?_ ?_)
    · rintro _ ⟨M,⟨t,h⟩,rfl⟩; exact ⟨⟨⟨M,t⟩,h⟩,rfl⟩
    · rintro _ ⟨⟨⟨M,t⟩,h⟩,rfl⟩; exact ⟨M,⟨t,h⟩,rfl⟩
  have h : ActRows R.torsAction hl.torsLength := {
    left := R.good_torsAction.rightExact_left
    right := R.good_torsAction.rightExact_right
    scale := fun M => (hl.probe (R.forgetTors M)).bundle }
  rw [e]
  exact ⟨h.compact, h.law⟩

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

namespace Point

open CategoryTheory.Langlands

theorem law {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} (x : Point R) : Law x := by
  let S := (ActionA.regular _).restrict x.rep.F
  let l := len x.rep.D
  have e (M X) : l (S M X) = l M * x X :=
    (len_tObj ..).trans (congrArg _ (x.len_rep X))
  have h : ActRows S l := {
    left := fun M => x.rep.rightExact.seq (tLeft_exact M).rightExact
    right := by
      intro X A B C f g a b
      have m {Y Z} (f : Mor Y Z) : (S.right X).map f = (tRight (x.rep.F X)).map f := by
        change f ⊗ₐ x.rep.F.map (aid X) = _
        rw [x.rep.F.map_aid]; rfl
      rw [m,m]
      exact (tRight_exact _).rightExact a b
    scale M X _ := by rw [e,x.apply_bundle]
  }
  have r (M) (hM : 0 < l M) : actRow S l M = x.coord :=
    funext fun X => by rw [actRow,e,mul_div_cancel_left₀ _ hM.ne']
  apply h.law
  apply IsPeak.of_max
  have u : 0 < l (tUnit _) := zero_lt_one.trans_eq (len_tUnit _).symm
  have v : actRows S l ⊆ {x.coord} := rows_subset S l isClosed_singleton r
  exact ⟨r _ u ▸ row_mem _ _ u, fun _ hp => le_of_eq (v hp)⟩

end Point

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open FundamentalCurve Filter Topology
open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval)

theorem slope_law [SlopeTensor R] : Point.Law (fun X => e.slope X 0) := by
  let l := e.length
  have iso {X Y : R.C} (i : IsoA X Y) : e.len X = e.len Y := by
    simp only [← e.eLength_toReal, e.eLength.iso i]
  have a (M X) : l (v.torsAction M X) = e.len (X ⊗ₒ v.forget M) :=
    iso (tBraid ..)
  have h : ActRows v.torsAction l := {
    left := v.good_torsAction.rightExact_left
    right := v.good_torsAction.rightExact_right
    scale M X _ := (a ..).trans ((e.len_tensor (Bundle.of X) (v.forget_local M)).trans
      (mul_comm ..))
  }
  apply h.law
  apply IsPeak.of_max
  constructor
  · apply isClosed_closure.mem_of_tendsto
      (show Tendsto (fun t X => e.trace X t / t) _ _ from tendsto_pi_nhds.mpr e.tendsto_trace_div)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let M : v.Tors := ⟨_,v.isLocal_window (-t) 0⟩
    have hl : l M = t := calc
      l M = e.trace (tUnit R.C) t := iso (tLUnit (v.forget M)).symm
      _ = t := (e.probe_trace t).unit.trans (max_eq_left ht.le)
    have eq : actRow v.torsAction l M = (fun X => e.trace X t / t) :=
      funext fun X => congrArg₂ _ (a M X) hl
    rw [← eq]; exact row_mem _ _ (hl.symm ▸ ht)
  · refine fun _ hp => rows_subset _ _
      (isClosed_Iic (a := fun X => e.slope X 0)) ?_ hp
    intro M hm X
    exact (div_le_iff₀ hm).mpr ((a ..).trans_le
      (e.len_le_slope_mul X (v.forget_local M)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Point ArithmeticIntersections Arith

variable [IsSylv.Realization.{0}] [HasWireRealizations.{0}]

/-- Compactness of spectrum and lexicographic point theorem. -/
theorem rowsCore : HavePointCore where
  compact R := by
    refine ⟨embedding.isInducing.isCompact_iff.mpr ?_⟩
    have e : Set.range (Point.coord (R := R)) = {p | Law p} :=
      Set.Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact x.law) (fun _ hp => Law.realize hp)
    rw [Set.image_univ,e]; exact Law.compact _
  compact_ratioSet hl := (ratioSet_core hl).1
  peak hl _ hp := ((ratioSet_core hl).2 hp).realize

/-- Evaluation point theorem. -/
theorem rowsEval (R : Arith) [SlopeTensor R] : EvalPointKit R where
  point_apply e := by
    obtain ⟨x,h⟩ := e.slope_law.realize
    exact e.point_apply_of_exists ⟨x,congrFun h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
