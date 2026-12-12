module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Integration
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureClip
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalPreservation

/-!
Local API (cf. PeriodBounds.FullBand.Metric; portions adapted from there,
same credits as usual).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}
variable [Arena.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

local notation "c" => anchor B X
local notation "A" => algebraMap ℝ (Ht B.U)

variable {l u : ℝ} {x y : Obj B X}

variable {z : Obj B X}

lemma FiniteDirection.refl (x : Obj B X) : FiniteDirection x x := ⟨0, by simp⟩

lemma FiniteDirection.trans (h : FiniteDirection x y) (k : FiniteDirection y z) : FiniteDirection x z := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  exact ⟨r+s, (D_triangle x y z).trans ((add_le_add hr hs).trans_eq (map_add ..).symm)⟩

lemma Neighbor.refl (x : Obj B X) : Neighbor x x := ⟨.refl x, .refl x⟩

lemma Neighbor.symm (h : Neighbor x y) : Neighbor y x := ⟨h.2,h.1⟩

lemma Neighbor.trans (h : Neighbor x y) (k : Neighbor y z) : Neighbor x z :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

lemma neighbor_iff_of_le (h : x ≤ y) :
    Neighbor x y ↔ ∃ r : ℝ, y.length - x.length ≤ A r := by
  rw [← D_of_le h]
  exact ⟨(·.2), fun k => ⟨⟨0,by rw [le_def.mp h, map_zero]⟩,k⟩⟩

lemma neighbor_opposite (x y : Obj B X) : Neighbor (x ⊓ y) x ↔ Neighbor y (x ⊔ y) := by
  rw [neighbor_iff_of_le inf_le_left, neighbor_iff_of_le le_sup_right, ← D_via_inf, ← D_via_sup]

lemma Neighbor.inf (h : Neighbor x y) : Neighbor x (x ⊓ y) := by
  apply Neighbor.symm
  rw [neighbor_iff_of_le inf_le_left, ← D_via_inf]
  exact h.1

lemma Neighbor.sup (h : Neighbor x y) : Neighbor x (x ⊔ y) := by
  rw [sup_comm, ← neighbor_opposite]
  exact h.symm.inf.symm

lemma Neighbor.lift_sq (h : Neighbor x y) : A (sq x y).toReal = sq x y := by
  obtain ⟨l,u,hx,hy⟩ := exists_band_pair x y
  rw [h.integral hx hy, Ht.toReal_ofReal]

lemma all_neighbors (m : ℝ) (hm : B.mass X ≤ A m) (x y : Obj B X) : Neighbor x y := by
  suffices ∀ x y : Obj B X, FiniteDirection x y from ⟨this x y,this y x⟩
  intro x y
  obtain ⟨l,u,hx,hy⟩ := exists_band_pair x y
  refine ⟨(u-l)*m, (D_mono_left hx.upper _).trans ((D_anti_right hy.lower _).trans ?_)⟩
  rw [D_of_le (anchor_mono hx.ordered), length_anchor, length_anchor,
    ← sub_mul, map_mul, ← map_sub]
  exact mul_le_mul_of_nonneg_left hm (by
    simpa using (algebraMap_strictMono (Ht B.U)).monotone (sub_nonneg.mpr hx.ordered))

/-- Saturated edge with fixed common caps. -/
structure SaturatedEdge (l u : ℝ) (x y : Obj B X) : Prop where
  left : Band l u x
  right : Band l u y
  le : x ≤ y
  neighbors : Neighbor x y
  gap : sq x y = algebraMap ℝ _ (u-l) * (y.length - x.length)

lemma SaturatedEdge.trans (h : SaturatedEdge l u x y) (k : SaturatedEdge l u y z) : SaturatedEdge l u x z := by
  refine ⟨h.left, k.right, h.le.trans k.le, h.neighbors.trans k.neighbors,
    le_antisymm (PureOn.sq_le h.left k.right (h.le.trans k.le)) ?_⟩
  refine le_trans ?_ (sq_via h.le k.le)
  rw [h.gap, k.gap, ← mul_add, add_comm, sub_add_sub_cancel]

lemma fullEdge_opposite (hx : Band l u x) (hy : Band l u y) :
    SaturatedEdge l u (x ⊓ y) x ↔ SaturatedEdge l u y (x ⊔ y) := by
  constructor
  · intro h
    refine ⟨hy, hx.sup hy, le_sup_right, (neighbor_opposite x y).mp h.neighbors, ?_⟩
    rw [sq_opposite, h.gap, ← D_via_sup, ← D_via_inf]
  · intro h
    refine ⟨hx.inf hy, hx, inf_le_left, (neighbor_opposite x y).mpr h.neighbors, ?_⟩
    rw [← sq_opposite, h.gap, ← D_via_sup, ← D_via_inf]

lemma SaturatedEdge.pure_iff (h : SaturatedEdge l u x y) : PureOn l u x ↔ PureOn l u y :=
  ⟨fun hx => hx.rise h.right h.le h.gap.ge,
   fun hy => hy.fall h.left h.le h.gap.ge⟩

lemma PureOn.fullEdge (hx : PureOn l u x) (hy : PureOn l u y) (h : x ≤ y)
    (k : Neighbor x y) : SaturatedEdge l u x y :=
  ⟨hx.band, hy.band, h, k, hx.sq_eq hy h⟩

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

lemma sq_of_D_shift {x' y' : Obj B Y} (h : Neighbor x y)
    (k : ∀ s : ℝ, 0 ≤ s → D (shift x' (-s)) y' = D (shift x (-s)) y)
    (k' : ∀ s : ℝ, 0 ≤ s → D (shift y' (-s)) x' = D (shift y (-s)) x) :
    sq x' y' = sq x y := by
  obtain ⟨l,u,hx,hy⟩ := exists_band_pair x y
  have p : 0 ≤ u-l := sub_nonneg.mpr hx.ordered
  have h' : Neighbor x' y' := by
    have dx : D x' y' = D x y := by simpa using k 0 le_rfl
    have dy : D y' x' = D y x := by simpa using k' 0 le_rfl
    simpa only [Neighbor, FiniteDirection, dx, dy] using h
  have ex : x' ≤ shift y' (u-l) := by
    rw [le_shift_iff, le_def, k _ p, ← le_def, ← le_shift_iff]
    exact hy.span hx
  have ey : y' ≤ shift x' (u-l) := by
    rw [le_shift_iff, le_def, k' _ p, ← le_def, ← le_shift_iff]
    exact hx.span hy
  rw [integral_formula h' p ex ey, h.integral hx hy]
  refine congrArg A (congrArg (2 * ·) (intervalIntegral.integral_congr ?_))
  intro s hs
  have q : 0 ≤ s := ((Set.uIcc_of_le p) ▸ hs : s ∈ Icc 0 (u-l)).1
  simp only [rate, k s q, k' s q]

lemma _root_.OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Tuned.sq {f : Obj B X → Obj B Y} (hf : Tuned f)
    {a b : Obj B X} (h : Retains f a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (k : Neighbor x y) :
    sq (f x) (f y) = sq x y :=
  sq_of_D_shift k (fun _ => hf.D_shift h hx hy) (fun _ => hf.D_shift h hy hx)

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj
