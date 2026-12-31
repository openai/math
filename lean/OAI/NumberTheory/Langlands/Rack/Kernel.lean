module

public import OAI.NumberTheory.Langlands.Average
public import OAI.NumberTheory.Langlands.Rack.Transfer
public import Mathlib.Order.Filter.Curry
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.Rack.Calls
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import Mathlib.Tactic.LinearCombination

/-!
# From a price kernel to a transfer map

Here we construct one transfer map from a two-variable price kernel
coupling families to points. We run optimization for this price
on each window, then let the window exhaust (an iterated limit).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Rack

open _root_.Filter Topology

variable {Ω X : Type*} {μ : Mean Ω}
  [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]

/-! ## Floor bounds -/

lemma gap_shift_bound (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    t * gap x (shift y t) ≤ dist x y ^ 2 := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun _ ↦ gap x (shift y t)) ht intervalIntegrable_const
    ((continuous_gap_shift x y).intervalIntegrable ..)
    (fun _ hs ↦ gap_shift_antitone _ _ hs.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [BTMetric.dist_sq]
  linear_combination h - sqGap_sub_shift x y t / 2 +
    sqGap_nonneg x (shift y t) / 2 + sqGap_nonneg x y / 2 + sqGap_nonneg y x

variable {x y : Ω → X}

lemma tendsto_mean_gap_shift (μ : Mean Ω) (bx : HasBound x) (by' : HasBound y) :
    Tendsto (fun t ↦ μ (fun s ↦ gap (x s) (shift (y s) t))) atTop (𝓝 0) := by
  have b (t) := bx.btGap (by'.btShift (HasBound.const t))
  refine squeeze_zero' (Eventually.of_forall (fun t ↦ μ.nonneg (b t) (fun s ↦ gap_nonneg ..))) ?_
    (tendsto_const_nhds.div_atTop (a := μ (fun s ↦ dist (x s) (y s) ^ 2)) tendsto_id)
  refine (eventually_gt_atTop 0).mono fun t ht ↦ ?_
  rw [id_eq, le_div_iff₀' ht, ← μ.const_mul]
  exact μ.mono ((b t).const_mul t) ((bx.dist by').pow 2) (fun s ↦ gap_shift_bound _ _ ht.le)

variable {u : X} {c : ℝ}

omit [MetricSpace X] [BT X] [BTMetric X] in
private lemma swap (μ : Mean Ω) (u z : X) (x : Ω → X) :
    gap u z - μ (fun s ↦ gap (x s) z) =
    gap z u - μ (fun s ↦ gap z (x s)) + (rk u - μ (fun s ↦ rk (x s))) := by
  have h := μ.congr (fun s ↦ gap_sub_gap_swap (x s) z)
  rw [μ.sub, μ.sub, μ.const] at h
  linarith [gap_sub_gap_swap u z]

lemma floor_bound (bx : HasBound x)
    (h : ∀ z, gap u z - μ (fun s ↦ gap (x s) z) ≤ c) :
    0 ≤ c ∧ rk u - μ (fun s ↦ rk (x s)) ≤ c := by
  constructor
  · have lim := (tendsto_mean_gap_shift μ bx (HasBound.const u)).const_add c
    rw [add_zero] at lim
    exact ge_of_tendsto' lim fun t ↦ (gap_nonneg ..).trans (sub_le_iff_le_add.mp (h (shift u t)))
  · have lim := (tendsto_mean_gap_shift μ (HasBound.const u) bx).const_add c
    rw [add_zero] at lim
    refine ge_of_tendsto' lim fun t ↦ ?_
    have hh := h (shift u (-t))
    rw [swap] at hh
    simp only [gap_shift_right (t := t)]
    linear_combination hh + gap_nonneg (shift u (-t)) u

private lemma rank_of_bounds (bx : HasBound x)
    (h : ∀ z, gap u z ≤ μ (fun s ↦ gap (x s) z))
    (k : ∀ z, gap z u ≤ μ (fun s ↦ gap z (x s))) :
    rk u = μ (fun s ↦ rk (x s)) := by
  rw [← sub_eq_zero]
  exact le_antisymm (floor_bound bx (fun z ↦ sub_nonpos.mpr (h z))).2
    (floor_bound bx (fun z ↦ by rw [swap]; exact add_le_of_nonpos_left (sub_nonpos.mpr (k z)))).1

/-! ## Price kernels -/

/-- Properties we need from the kernel. -/
structure Kernel (J : JensenTest Ω) (p : (Ω → X) → X → ℝ) : Prop where
  price {x : Ω → X} (bx : HasBound x) : Price (p x)
  uncross {x y : Ω → X} (bx : HasBound x) (by' : HasBound y) (h : x ≤ y) :
    Uncross (p x) (p y)
  cost {x y : Ω → X} (bx : HasBound x) (by' : HasBound y) (u : X) :
    p y u - p x u ≤ J.source (fun s ↦ gap (x s) (y s))
  fix (v u : X) : p (fun _ ↦ v) u = gap u v
  equivariant {x : Ω → X} (bx : HasBound x) {h} (hh : h ∈ J.h) (u : X) :
    p (fun s ↦ shift (x s) (h s)) (shift u (h J.center)) = p x u

namespace Kernel

variable [CAT0 X] [CompleteSpace X] [Nonempty X]
variable {J : JensenTest Ω} {p : (Ω → X) → X → ℝ} (K : Kernel J p)
local instance : RankCC X := BTMetric.rankCC X
include K
variable {a b : X}

private lemma shelf_bound (bx : HasBound x) (by' : HasBound y) (h : a ≤ b) :
    gap (shelf a b (p x)) (shelf a b (p y)) ≤ J.source (fun s ↦ gap (x s) (y s)) := by
  have bi : HasBound (x ⊓ y) := bx.btInf by'
  have pi := K.price bi
  have px := K.price bx
  rw [gap]
  refine le_trans (sub_le_sub_left (rk_mono (le_inf
    ((K.uncross bi bx inf_le_left).shelf_le pi px h h le_rfl le_rfl)
    ((K.uncross bi by' inf_le_right).shelf_le pi (K.price by') h h le_rfl le_rfl))) _) ?_
  rw [pi.rank_shelf h, px.rank_shelf h]
  have ha := K.cost bi bx a
  rw [J.source.congr (fun s ↦ gap_eq_zero.mpr (show (x ⊓ y) s ≤ x s from inf_le_left)),
    Mean.const] at ha
  have hb := K.cost bx bi b
  have e (s) : gap (x s) ((x ⊓ y) s) = gap (x s) (y s) := by
    rw [gap, gap, inf_eq_right.mpr (show (x ⊓ y) s ≤ x s from inf_le_left)]
    rfl
  rw [J.source.congr e] at hb
  linear_combination ha + hb

private lemma shelf_const (h : a ≤ b) (v) :
    shelf a b (p (fun _ ↦ v)) = (v ⊓ b) ⊔ a :=
  (K.price (HasBound.const v)).shelf_gap h (K.fix v)


private lemma dist_bound (bx : HasBound x) (ha : a ≤ u) (hb : u ≤ b) :
    dist (shelf a b (p x)) u ≤ √(J.source (fun s ↦ dist (x s) u ^ 2)) := by
  obtain ⟨C, h⟩ := bx.dist_le u
  apply Real.le_sqrt_of_sq_le
  suffices dist (shelf a b (p x)) u ^ 2 / 1 ≤ J.source (fun s ↦ dist (x s) u ^ 2 / 1) by
    simpa only [div_one] using this
  refine dist_sq_compare _ bx (HasBound.const u) (HasBound.const 1) zero_lt_one
    (fun _ ↦ zero_le_one) (C := C) (fun s ↦ by simpa only [mul_one] using h s) ?_ ?_
  · intro t ht
    rw [one_mul]
    have g := K.shelf_bound bx (HasBound.const (shift u t)) (ha.trans hb)
    rw [K.shelf_const (ha.trans hb)] at g
    exact (gap_anti_right (sup_le inf_le_left (ha.trans (le_shift _ ht))) _).trans g
  · intro t ht
    simp only [one_mul, gap_shift_right]
    have g := K.shelf_bound (HasBound.const (shift u (-t))) bx (ha.trans hb)
    have l := (shift_le u (neg_nonpos.mpr ht)).trans hb
    rw [K.shelf_const (ha.trans hb), inf_eq_left.mpr l] at g
    exact (gap_mono_left le_sup_left _).trans g

end Kernel

/-! ## Exhaustion along iterated limits -/

def exhaust : Filter (ℝ × ℝ) := atTop.curry atTop

instance : exhaust.NeBot :=
  (frequently_true_iff_neBot exhaust).mp ((frequently_curry_iff _).mpr
    (Eventually.frequently (Eventually.of_forall fun _ ↦
      (frequently_true_iff_neBot _).mpr inferInstance)))

private lemma fst : Tendsto Prod.fst exhaust atTop :=
  tendsto_fst.mono_left curry_le_prod

private lemma snd : Tendsto Prod.snd exhaust atTop :=
  tendsto_snd.mono_left curry_le_prod

lemma eventually_bounds : ∀ᶠ t in exhaust, -t.1 ≤ t.2 := by
  filter_upwards [fst.eventually (eventually_ge_atTop 0), snd.eventually (eventually_ge_atTop 0)]
    with t h k
  exact (neg_nonpos.mpr h).trans k

private lemma along (s : ℝ) :
    Tendsto (fun t ↦ (t.1 - s, t.2 + s)) exhaust exhaust := by
  intro U h
  have ht : Tendsto (fun a ↦ a - s) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right _ (-s) tendsto_id
  have hu : Tendsto (fun b ↦ b + s) atTop atTop :=
    tendsto_atTop_add_const_right _ s tendsto_id
  exact mem_curry_iff.mpr ((ht.eventually (mem_curry_iff.mp h)).mono (fun _ ↦ hu.eventually))

section
variable {Y : Type*} [TopologicalSpace Y] {f : ℝ × ℝ → Y} {g : ℝ → Y} {y₀ : Y}

private lemma iterated (h : Tendsto g atTop (𝓝 y₀))
    (k : ∀ᶠ l in atTop, Tendsto (fun t ↦ f (l,t)) atTop (𝓝 (g l))) :
    Tendsto f exhaust (𝓝 y₀) :=
  fun _ hU ↦ mem_curry_iff.mpr <|
    (k.and (h.eventually (eventually_eventually_nhds.mpr hU))).mono fun _ hk ↦
      hk.1.eventually hk.2

end

namespace Kernel

variable [CAT0 X] [CompleteSpace X] [Nonempty X] [Zero X]
variable {J : JensenTest Ω} {p : (Ω → X) → X → ℝ} (K : Kernel J p)

def output (p : (Ω → X) → X → ℝ) (x : Ω → X) : X :=
  limUnder exhaust (fun t ↦ shelf (shift 0 (-t.1)) (shift 0 t.2) (p x))

include K

lemma limit (bx : HasBound x) :
    Tendsto (fun t ↦ shelf (shift 0 (-t.1)) (shift 0 t.2) (p x)) exhaust (𝓝 (output p x)) := by
  let := BTMetric.orderClosedTopology X
  let := BTMetric.rankCC X
  have P := K.price bx
  let a (r : ℝ) : X := shift 0 (-r)
  let b (r : ℝ) : X := shift 0 r
  have A {r : ℝ} (hr : 0 ≤ r) : a r ≤ 0 := shift_le _ (neg_nonpos.mpr hr)
  have B {r : ℝ} (hr : 0 ≤ r) : 0 ≤ b r := le_shift _ hr
  let f r t := shelf (a r) (b t) (p x)
  let g r := limUnder atTop (f r)
  have k (r) (hr : 0 ≤ r) : Tendsto (f r) atTop (𝓝 (g r)) :=
    BTMetric.tendsto_of_mono _ 0
      (fun _ hu _ hv h ↦ P.uncross.shelf_le P P ((A hr).trans (B hu)) ((A hr).trans (B hv))
        le_rfl (shift_mono_right _ h))
      (fun _ ht ↦ K.dist_bound bx (A hr) (B ht))
  have h : Tendsto g atTop (𝓝 (limUnder atTop g)) :=
    BTMetric.tendsto_of_anti _ 0
      (fun _ hu _ hv h ↦ le_of_tendsto_of_tendsto (k _ hv) (k _ hu)
        ((eventually_ge_atTop 0).mono fun _ ht ↦ P.uncross.shelf_le P P
          ((A hv).trans (B ht)) ((A hu).trans (B ht))
          (shift_mono_right _ (neg_le_neg h)) le_rfl))
      (fun _ hr ↦ le_of_tendsto ((k _ hr).dist tendsto_const_nhds)
        ((eventually_ge_atTop 0).mono fun _ ht ↦ K.dist_bound bx (A hr) (B ht)))
  have lim := iterated (f := fun t ↦ f t.1 t.2) h ((eventually_ge_atTop 0).mono k)
  have e : output p x = limUnder atTop g := lim.limUnder_eq
  rw [e]; exact lim

private lemma gap_limit (bx : HasBound x) (by' : HasBound y) :
    gap (output p x) (output p y) ≤ J.source (fun s ↦ gap (x s) (y s)) :=
  le_of_tendsto ((BTMetric.continuous_gap.tendsto _).comp
    ((K.limit bx).prodMk_nhds (K.limit by')))
    (eventually_bounds.mono fun _ h ↦ K.shelf_bound bx by' (shift_mono_right _ h))

private lemma fixed (bx : HasBound x) (e : ∀ z, p x z = gap z u) : output p x = u := by
  let := BTMetric.rankCC X
  let a (t : ℝ × ℝ) := shift (0 : X) (-t.1)
  let b (t : ℝ × ℝ) := shift (0 : X) t.2
  let f t := (u ⊓ b t) ⊔ a t
  have l : Tendsto f exhaust (𝓝 (output p x)) :=
    (K.limit bx).congr' (eventually_bounds.mono fun _ h ↦
      (K.price bx).shelf_gap (shift_mono_right _ h) e)
  have tail (z w : X) : Tendsto (fun t ↦ gap z (shift w t)) atTop (𝓝 0) := by
    simpa only [J.source.const] using
      tendsto_mean_gap_shift J.source (HasBound.const z) (HasBound.const w)
  refine le_antisymm (gap_nonpos.mp (le_of_tendsto_of_tendsto'
    ((BTMetric.continuous_gap.tendsto _).comp (l.prodMk_nhds tendsto_const_nhds))
    ((tail 0 u).comp fst) ?_))
    (gap_nonpos.mp (le_of_tendsto_of_tendsto'
      ((BTMetric.continuous_gap.tendsto _).comp (tendsto_const_nhds.prodMk_nhds l))
      ((tail u 0).comp snd) ?_))
  · intro t
    change gap ((u ⊓ b t) ⊔ a t) u ≤ gap 0 (shift u t.1)
    rw [gap_shift_right, sup_comm, BT.gap_sup_of_le _ inf_le_left]
  · intro t
    refine (gap_anti_right le_sup_left u).trans ?_
    change gap u (u ⊓ b t) ≤ gap u (b t)
    rw [gap, gap, inf_eq_right.mpr inf_le_left]

private lemma fixed_const (v) : output p (fun _ ↦ v) = v :=
  K.fixed (HasBound.const v) (K.fix v)

/-- Transfer obtained from the kernel. -/
def transfer (K : Kernel J p) : Transfer J X where
  toFun := output p
  map_const := by exact K.fixed_const
  gap_le := by exact K.gap_limit
  rank {x} bx := by
    exact rank_of_bounds bx
      (fun z ↦ by simpa only [K.fixed_const] using K.gap_limit bx (HasBound.const z))
      (fun z ↦ by simpa only [K.fixed_const] using K.gap_limit (HasBound.const z) bx)
  map_shift {x} bx {h} hh := by
    let := BTMetric.rankCC X
    have bh := bx.btShift (J.bounded hh)
    let s := h J.center
    have met := BTMetric.isometry_shift (X := X) s
    refine tendsto_nhds_unique ((K.limit bh).comp (along s))
      (((met.continuous.tendsto _).comp (K.limit bx)).congr' (eventually_bounds.mono fun t ht ↦ ?_))
    have e := map_shelf (K.price bx) (K.price bh) (shift_mono_right 0 ht) _
      (shiftIso X s).surjective met (fun _ _ ↦ shift_le_shift_iff)
      (fun _ ↦ BT.rk_shift ..) (K.equivariant bx hh)
    simpa only [Function.comp_apply, shiftIso_apply, BT.shift_shift, sub_eq_add_neg,
      neg_add, neg_neg] using e

lemma sends (bx : HasBound x) (e : ∀ z, p x z = gap z u) : K.transfer x = u :=
  K.fixed bx e

end Kernel

end OAI.NumberTheory.Langlands.Rack
