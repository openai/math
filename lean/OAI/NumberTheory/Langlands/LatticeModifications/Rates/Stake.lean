module

public import OAI.NumberTheory.Langlands.Portrait.ProfileWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.TailTariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good.VocalTangent

import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Two-sided pricing

A generic cut is at or above a score threshold in one direction (e.g.,
the worker cut at a leaf). Displacement pricing gives containment, except
for an exponentially small error, when priced according to Busemann fees
between **any two** probes in a scalar vocal realization. This is via
the two-sided core estimates `Tariffs` and `tail_fare`. The comparison
is of window images after delays; no need to adjoin excess-variance
remainders.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands
open scoped Ac
open EN LForm.Cell

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} {A : Lab K}


/-- A position at some threshold. -/
structure Stake {K : LabelKit} (G : Geo K) (A : Lab K) where
  dir : Tits (State G A)
  line : ℝ

/-- Realization assumptions. -/
structure Studio (V : Vocal R G) : Prop where
  good : V.Good
  portray {A : Lab K} (x : State G A) : ∃ D, Nonempty (Portrait (V.draw x) D)

namespace Stake

variable (u : Stake G A)

def tax : ℝ := (dist u.dir 0)^2 / 2 - u.line
abbrev fee := beta u.dir

def cut (V : Vocal R G) : Sb (R.fiber.wire A) := (V.score u.dir).ge u.line

variable (hq : Studio V) {s : Sb (R.fiber.wire A)}

attribute [local instance] BT.Flat.cat
variable [BT.AptAPI.{0}]
include hq

lemma advance (hs : s ≤ u.cut V) (x : State G A) :
    shift (restrict s.incl_monic (V.draw x)) u.line ≤
      restrict s.incl_monic (V.draw (u.dir.ray x 1)) := by
  apply EBT.Cell.val_le.mp
  rw [val_restrict, ← hq.good.advance]
  refine CForm.restrict_advance _ ?_ _
  rw [s.range_incl, Score2.toScore_scale, Score.scale_one]
  exact hs

variable [TangentAPI.{0, 0}] [ResidueKit.{0}] [Subsingleton (Eval C)]

theorem tariffs (hs : s ≤ u.cut V) :
    Tariffs (fun x => restrict s.incl_monic (V.draw x)) u.dir u.tax := by
  intro x y
  obtain ⟨_,⟨a⟩⟩ := hq.portray x
  refine ⟨_, hq.good.bias_portrait a y u.dir, ?_⟩
  intro t c hc
  have sl : SliceMap (restrict (L := R.base A) s.incl_monic) := by
    refine ⟨fun _ _ => EBT.Cell.ext (CForm.restrict_inf ..), restrict_shift _, fun x y => ?_⟩
    rw [EBT.Cell.gap_eq, EBT.Cell.gap_eq]
    exact ENNReal.toReal_mono (EBT.Cell.finite x y) (CForm.egap_restrict ..)
  refine (tail_fare a.resid sl (u.advance hq hs x) a.resid.good
    (hq.good.gaussianStates _) ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨y,rfl⟩ _ hc).trans_eq ?_
  rw [(hq.good.isometry _).dist_eq, (hq.good.isometry _).dist_eq,
    dist_comm x (u.dir.ray ..), Tits.dist_ray_base _ _ zero_le_one, one_mul]
  rfl

/-- Defect when the fee through x is higher than the fee through y,
taking into account offsets, delays and Busemann. -/
theorem compare (hs : s ≤ u.cut V) {x y : State G A} {k l : ℝ}
    {x' y' z : R.space A} {B D E : FB C}
    (hx : shift (V.draw x) k = x') (hy : shift (V.draw y) l = y')
    (a : Portrait x' B) (b : Portrait y' D) (e : Portrait z E)
    (ha : x' ≤ z) (hb : y' ≤ z)
    {H d d' m c : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (hd' : 0 ≤ d') (hc : 0 < c)
    (hm : m ≤ d - d' + l - k - u.fee y x) :
    gap ((tau d _).push (a.carried e ha H s)) ((tau d' _).push (b.carried e hb H s)) ≤
      toll u.tax m (dist x y) c / c := by
  refine (Portrait.fee_gap _ _ _ _ _ hH hd hd' s).trans ?_
  rw [← hx, ← hy, restrict_shift, restrict_shift, gap_shift_left, shift_shift, shift_shift,
    show l + (d - d' + -k) = beta u.dir y x + (d - d' + l - k - u.fee y x) by unfold fee; ring]
  rw [dist_comm]
  refine ((u.tariffs hq hs).bound ((continuous_restrict _).comp
    (hq.good.isometry _).continuous) _ _ hc _).trans ?_
  exact div_le_div_of_nonneg_right (toll_mono hc.le le_rfl hm dist_nonneg le_rfl) hc.le

end Stake
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
