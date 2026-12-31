module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# One-period test for the core stabilizer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}

open Profile

namespace OneBeat

variable [Ambient R] [EvalRank] [TangentAPI]
variable {p : Nat.Primes} (e : P.Eval p)
variable {g : P.Eval p → G} (v : l.ValidAt p g)
include v

local notation "w" => logPrime p
local notation "K" => l.kernel w

theorem separated {x y : ℝ} (len : y - x ≤ w) {a b : Profile G}
    (fit : a ⊔ b ≤ slab x y 1) :
    e.tanGap (P.spec p) (t.T w) (K a) (K b) = t.mult * (b - a).mass := by
  have := v.tape.places.spec v.mem
  have wide := le_of_eq (one_mul w)
  have aR := v.label.interp_slab v.tape v.mem len zero_le_one wide (le_sup_left.trans fit)
  have bR := v.label.interp_slab v.tape v.mem len zero_le_one wide fit
  unfold Tape.Label.Interp at aR bR
  apply tendsto_nhds_unique (e.tendsto_tanGap ..)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d pos
  have r (f : Profile G) : e.len (l.spKernel p w (-d) 0 f).obj = d * rk (K f) :=
    (e.len_sp (P.spec p) (-d) 0 (t.T w) (K f)).trans
      (by rw [show width (-d) 0 = d by simp [width,(show 0 < d from pos).le]]; rfl)
  change _ = e.gap (l.spKernel _ _ _ _ _) (l.spKernel _ _ _ _ _) / d
  rw [Place.Eval.gap, ← v.sp_sup_slab len zero_le_one wide fit,r,r,
    ← mul_sub, mul_div_cancel_left₀ _ (show 0 < d from pos).ne']
  have m := mass_sup b a
  rw [sup_comm] at m
  rw [m,mul_add,← aR] at bR
  linarith only [bR]

variable [T2Space G]

open TimeGroup Set _root_.MeasureTheory

theorem short {z : TimeGroup G} (hz : |z.1.toAdd| < w)
    (stab : ∀ f : Profile G,
      e.tanDist (P.spec p) (t.T w) (K f) (K (f.right z)) = 0) :
    z = 1 := by
  by_contra ne
  let x := (z.1.toAdd - w) / 2
  let y := (z.1.toAdd + w) / 2
  have b0 : 0 ∈ Ioo x y := by
    unfold x y; constructor <;> linarith [(abs_lt.mp hz).1,(abs_lt.mp hz).2]
  have bz : z.1.toAdd ∈ Ioo x y := by
    unfold x y; constructor <;> linarith [(abs_lt.mp hz).1,(abs_lt.mp hz).2]
  obtain ⟨V,U,ov,ou,zv,one,dis⟩ := t2_separation ne
  let a : Profile G := slab x y 1
  let f := a ⊓ a.right z⁻¹ ⊓ a.restrict ou.measurableSet
  have fit : f ⊔ f.right z ≤ a := by
    refine sup_le (inf_le_left.trans inf_le_left) ?_
    simpa using right_mono z (show f ≤ a.right z⁻¹ from inf_le_left.trans inf_le_right)
  have sep := separated e v (show y - x ≤ w by unfold x y; linarith) fit
  have q := le_antisymm ((e.tanGap_le_tanDist ..).trans_eq (stab f)) (e.tanGap_nonneg ..)
  rw [sep,(mul_eq_zero_iff_left v.tape.mult_pos.ne'),mass_sub_eq_zero_iff] at q

  let I := {u : TimeGroup G | u.1.toAdd ∈ Ioo x y}
  have oi : IsOpen I := isOpen_Ioo.preimage
    (show Continuous (fun u : TimeGroup G => u.1.toAdd) from continuous_fst)
  have high {u} (hu : u ∈ I) : a u = 1 :=
    (bar_mem .univ 1 ⟨⟨hu.1,hu.2.le⟩,mem_univ _⟩).trans (max_eq_left zero_le_one)
  have op := (ov.inter oi).inter ((ou.inter oi).preimage (continuous_id.mul_const z⁻¹))
  refine (op.measure_pos (kappa G)
    ⟨z,⟨zv,bz⟩, show z * z⁻¹ ∈ U ∩ I by rw [mul_inv_cancel]; exact ⟨one,b0⟩⟩).ne'
      (measure_mono_null ?_ (ae_iff.mp q))
  rintro u ⟨⟨uv,b⟩,hu,b'⟩
  simp only [id_eq] at hu b'
  have low : f u ≤ 0 :=
    le_trans (show f u ≤ U.indicator a u from inf_le_right)
      (indicator_of_notMem (dis.notMem_of_mem_left uv) _).le
  change ¬ f (u * z⁻¹) ≤ f u
  apply not_le.mpr
  refine low.trans_lt (lt_min (lt_min (by rw [high b']; exact one_pos) ?_) ?_)
  · rw [right_apply,inv_inv,inv_mul_cancel_right,high b]; exact one_pos
  · change 0 < U.indicator a (u * z⁻¹)
    rw [indicator_of_mem hu,high b']; exact one_pos

end OneBeat
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
