module

public import OAI.NumberTheory.Langlands.Score.Score
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-!
# Intervals and induced scores

P1 ambient and measurements § pair. Interval type carries normalized rank.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands

variable {L : Type*}

/-- Interval of a lattice. Wrapped (rather than the bare set subtype)
to give uniform instances. -/
@[ext] structure RankIcc [LE L] {a b : L} (h : a ≤ b) where
  val : L
  lower : a ≤ val
  upper : val ≤ b

namespace RankIcc

variable [Lattice L] {a b : L} (h : a ≤ b)

instance : CoeOut (RankIcc h) L := ⟨val⟩

variable {h} in
theorem val_injective : Function.Injective (@val L _ a b h) :=
  fun _ _ => RankIcc.ext

instance : Lattice (RankIcc h) where
  __ := PartialOrder.lift val val_injective
  sup x y := ⟨x.val ⊔ y.val, x.lower.trans le_sup_left, sup_le x.upper y.upper⟩
  inf x y := ⟨x.val ⊓ y.val, le_inf x.lower y.lower, inf_le_left.trans x.upper⟩
  le_sup_left _ _ := (le_sup_left (α := L))
  le_sup_right _ _ := (le_sup_right (α := L))
  inf_le_left _ _ := (inf_le_left (α := L))
  inf_le_right _ _ := (inf_le_right (α := L))
  sup_le _ _ _ := sup_le (α := L)
  le_inf _ _ _ := le_inf (α := L)

instance : BoundedOrder (RankIcc h) where
  bot := ⟨a, le_rfl, h⟩
  top := ⟨b, h, le_rfl⟩
  bot_le := lower
  le_top := upper

@[simp] theorem val_bot : (⊥ : RankIcc h).val = a := rfl
@[simp] theorem val_top : (⊤ : RankIcc h).val = b := rfl

section
variable {h} (x y : RankIcc h)

theorem le_def : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp] theorem val_sup : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf : (x ⊓ y).val = x.val ⊓ y.val := rfl
end

/-- Restrict to the upper endpoint, then take the image in the quotient
over the lower endpoint. -/
def cut (x : L) : RankIcc h :=
  ⟨x ⊓ b ⊔ a, le_sup_right, sup_le inf_le_right h⟩

@[simp] theorem val_cut (x : L) : (cut h x).val = x ⊓ b ⊔ a := rfl

@[simp] theorem cut_val (x : RankIcc h) : cut h x.val = x :=
  val_injective (by rw [val_cut, inf_eq_left.mpr x.upper, sup_eq_left.mpr x.lower])

theorem cut_mono : Monotone (cut h) :=
  fun _ _ le => (le_def ..).mpr (sup_le_sup (inf_le_inf le le_rfl) le_rfl)

variable [Ranked L]

instance : Ranked (RankIcc h) where
  rk x := rk x.val - rk a
  rk_strictMono := fun _ _ h => sub_lt_sub_right (rk_strictMono (α := L) h) _
  rk_sup_add_rk_inf x y := by
    rw [val_sup, val_inf]
    linarith [rk_sup_add_rk_inf x.val y.val]

instance : MetricSpace (RankIcc h) := Ranked.metricSpace _

instance : RankMetric (RankIcc h) := ⟨fun _ _ => rfl⟩

variable {h} in
theorem rk_eq (x : RankIcc h) : rk x = rk x.val - rk a := rfl

variable {h} in
theorem rdist_eq_val (x y : RankIcc h) : rdist x y = rdist x.val y.val := by
  rw [rdist_eq, rdist_eq, rk_eq, rk_eq, val_sup, val_inf]
  linarith

theorem isometry_val [MetricSpace L] [RankMetric L] : Isometry (val : RankIcc h → L) :=
  isometry_iff_dist_eq.mpr fun x y => by rw [dist_eq_rdist, dist_eq_rdist, rdist_eq_val]

open scoped RankMetric in
theorem continuous_cut [MetricSpace L] [RankMetric L] : Continuous (cut h) := by
  rw [(isometry_val h).isEmbedding.continuous_iff]
  exact (continuous_id.inf continuous_const).sup continuous_const

instance [RankCC L] : CompleteSpace (RankIcc h) := by
  let := Ranked.metricSpace L
  have hr : range (val : RankIcc h → L) = Icc a b := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y.lower,y.upper⟩, fun hx => ⟨⟨x,hx.1,hx.2⟩,rfl⟩⟩
  rw [completeSpace_iff_isComplete_range (isometry_val h).isUniformInducing, hr]
  exact isComplete_Icc_rk a b

instance [RankCC L] : RankCC (RankIcc h) := RankMetric.rankCC_of_completeSpace _

instance [RankCC L] : CompleteLattice (RankIcc h) := Ranked.completeLattice _

instance [RankCC L] : CutOK (RankIcc h) where
  rk_bot := by rw [rk_eq, val_bot, sub_self]

end RankIcc

namespace Score

variable [CompleteLattice L] [Ranked L] [CutOK L] {a b : L} (F : Score L) (h : a ≤ b)

/-- Score induced on a subquotient. -/
def slice : Score (RankIcc h) :=
  letI := Ranked.metricSpace L
  F.push (RankIcc.cut h) (RankIcc.cut_mono h) (RankIcc.continuous_cut h)
    (RankIcc.val_injective (by simp))
    (RankIcc.val_injective (by simp [sup_eq_left.mpr h]))

@[simp] theorem ge_slice (t : ℝ) : (F.slice h).ge t = RankIcc.cut h (F.ge t) := rfl

@[simp] theorem gt_slice (t : ℝ) : (F.slice h).gt t = RankIcc.cut h (F.gt t) := by
  let := Ranked.metricSpace L
  unfold slice
  exact F.gt_push t

end Score

end OAI.NumberTheory.Langlands
