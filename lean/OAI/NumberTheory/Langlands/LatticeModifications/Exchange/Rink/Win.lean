module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Season
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Finish
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import Mathlib.Tactic.Ring

/-!
# Applying Exchange at high widths
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair Filter
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S}
  {g : Game x y M ι}
  {W J : Type*} [AddCommGroup W] [Module ℝ W]
  {D : Course W J} {c : Collar W} {Ω : M}

omit [GeneralizedBooleanAlgebra M] [Finite ι] in
theorem Spikes.growth [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    {a : ℝ} (h : Spikes g D Ω a) (hv : D.Valid g.m) :
    Growth g Ω := by
  obtain ⟨C,hC⟩ := D.eventually_paid hv a
  refine ⟨C, fun p hp => ?_⟩
  obtain ⟨u,hu⟩ := h p hp
  refine ⟨u,hu.mono ?_⟩
  rintro t ⟨w,hw⟩
  obtain ⟨n, ⟨s,t',step,b,pos,wt,tic,pay,ear,paid⟩, hn⟩ :=
    (hw.and_eventually (hC w (p g.i) (by exact_mod_cast hp))).exists
  exact ⟨s,t',step,b,_,pos,wt,tic,pay,by rwa [ear,paid]⟩

variable [TensorMeasured S] {r : TicketRun x y ι}

omit [Finite ι] in
private theorem lap_loss {a n v : ℝ} (h : Lap g D c Ω r a n v) :
    loss g Ω r ≤ D.T / n ^ g.m * (a * D.residual c n + 4 * gateKernel g Ω r) := by
  have high : ∑ k ∈ Finset.range r.last, feeLeak g Ω r k ≤
      a * ∑ k ∈ Finset.range D.last, D.q k * D.increment c n k := by
    rw [Finset.mul_sum, ← h.last]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [feeLeak, h.paid k hk, Course.increment]
    exact (sub_le_sub (h.bill_high k hk) le_rfl).trans_eq (by ring)
  rw [loss, ← h.tax]
  refine mul_le_mul_of_nonneg_left ?_ h.works.nonneg
  rw [gateLeak, h.base, Cut.pad, len_tObj, Sb.rk_tRight_sub,
    h.whole, h.core, h.works.input]
  rw [Course.residual, Course.base]
  exact (add_le_add
    (add_le_add le_rfl (add_le_add (sub_le_sub h.bill_base le_rfl) le_rfl)) high).trans_eq (by ring)

variable [TrialAPI.{u,v}] [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
  {area paired : M → ℝ} {v reading : ℝ}

/-- Bin estimate, with explicit collar cost. -/
theorem SetUp.bound (h : SetUp g D Ω area paired) {b : M} (hb : b ≤ Ω)
    (hp : Bin g D b area c v) :
    |paired b - factor g * (D.κ * area b * v)| ≤
      |factor g| * D.T * D.κ * area b * D.error c := by
  obtain ⟨w,hw,gate⟩ := hp.refine_gate
  apply bound_limit h.course hp.exc hw
  intro ε he
  refine ((gate ε he).and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro n ⟨⟨p,err,sum,hits⟩,hn⟩
  refine Bound.mono ?_ h.course.tax hn sum
  rw [← h.area_add.sum_parts p, ← h.paired_add.sum_parts p]
  apply Bound.sum
  intro i hi
  obtain ⟨r,hr,he⟩ := hits i hi
  refine Bound.mono ?_ h.course.tax hn he
  have hiΩ := (p.le hi).trans hb
  have est := TrialAPI.bound h.good (h.gallery i hiΩ) (h.growth i hiΩ) hr.works
  rw [hr.fee] at est
  exact est.trans (mul_le_mul_of_nonneg_left (lap_loss hr) (abs_nonneg _))

theorem Season.paired_eq (h : Season g D Ω area paired reading) :
    paired Ω = factor g * (D.κ * reading) := by
  apply finish (area := area) (T := D.T)
  intro ε he
  obtain ⟨p,v,hv,ok⟩ := h.samples ε he
  refine ⟨p.parts,v,hv,h.area_add.sum_parts p,h.paired_add.sum_parts p,?_⟩
  intro i hi
  obtain ⟨c,hc,le⟩ := ok i hi
  exact (h.toSetUp.bound (p.le hi) hc).trans
    (mul_le_mul_of_nonneg_left le (mul_nonneg (mul_nonneg
      (mul_nonneg (abs_nonneg _) h.course.tax) h.course.kappa) (h.area_nonneg i)))

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
