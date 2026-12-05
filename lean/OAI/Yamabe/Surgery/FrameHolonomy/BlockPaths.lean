module

public import OAI.Yamabe.Surgery.Pants.CollarTopology
public import OAI.Yamabe.Surgery.DiscreteConnection.HorizontalSections
import Mathlib.Tactic.Group

namespace OAI

/-!
# Horizontal sections, I: individual blocks

The central object below is `HorizontalSection`, a system of four horizontal frames on
a pants-product block. We prepare two ingredients:

* `Radial` contractions of hexagons, their edges and products;
* the `hat` rule for extending frames over unwrapped cuffs.

We then prove the existence of `HorizontalSection`, analyze its transitions, and extend
to cuffs. In particular `HorizontalSection.cornerSection` lives on a product of two unwrapped
cuff charts.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Surgery.FrameHolonomy

open Filter Set Topology

/-!
## Radial interpolation criterion

`Radial a b` says there is a continuous contraction on `a` that immediately
enters `b`. Every set sandwiched between `a` and `b` has the same property.
-/

section Radial

open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Radial (a b : Set X) : Prop :=
  ∃ (f : I × X → X) (o : X), ContinuousOn f (univ ×ˢ a) ∧
    (∀ x ∈ a, f (0, x) = x) ∧ (∀ x ∈ a, f (1, x) = o) ∧
    (∀ t : I, t ≠ 0 → ∀ x ∈ a, f (t, x) ∈ b)

namespace Radial

variable {a b : Set X} {c d : Set Y}

theorem mono {a' b' : Set X} (h : Radial a b) (ha : a' ⊆ a) (hb : b ⊆ b') :
    Radial a' b' := by
  obtain ⟨f, o, hc, h0, h1, he⟩ := h
  exact ⟨f, o, hc.mono (prod_mono Subset.rfl ha), fun _ hx => h0 _ (ha hx),
    fun _ hx => h1 _ (ha hx), fun t ht _ hx => hb (he t ht _ (ha hx))⟩

theorem prod (h : Radial a b) (h' : Radial c d) :
    Radial (a ×ˢ c) (b ×ˢ d) := by
  obtain ⟨f, o, hc, h0, h1, he⟩ := h
  obtain ⟨g, p, kc, k0, k1, ke⟩ := h'
  refine ⟨(fun z => (f (z.1, z.2.1), g (z.1, z.2.2))), (o, p), ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.prodMk ?_ ?_
    · exact hc.comp' (continuousOn_fst.prodMk continuousOn_snd.fst) fun z hz => ⟨hz.1, hz.2.1⟩
    · exact kc.comp' (continuousOn_fst.prodMk continuousOn_snd.snd) fun z hz => ⟨hz.1, hz.2.2⟩
  · intro z hz; dsimp; rw [h0 _ hz.1, k0 _ hz.2]
  · intro z hz; dsimp; rw [h1 _ hz.1, k1 _ hz.2]
  · exact fun t ht z hz => ⟨he t ht _ hz.1, ke t ht _ hz.2⟩

private theorem line_continuous {f : I × X → X}
    (hc : ContinuousOn f (univ ×ˢ a)) {x : X} (hx : x ∈ a) :
    Continuous fun t => f (t, x) :=
  continuousOn_univ.mp <| hc.comp' (continuousOn_id.prodMk continuousOn_const)
    fun _ ht => ⟨ht, hx⟩

theorem dense (h : Radial a b) : a ⊆ closure b := by
  obtain ⟨f, _, hc, h0, _, he⟩ := h
  intro x hx
  have hz : (0 : I) ∈ closure (Ioc 0 1) := by
    rw [closure_Ioc (by exact zero_ne_one)]
    exact ⟨le_rfl, zero_le_one⟩
  have hs : (fun t => f (t, x)) '' Ioc 0 1 ⊆ b :=
    image_subset_iff.mpr fun t ht => he t ht.1.ne' x hx
  rw [← h0 x hx]
  exact closure_mono hs (mem_closure_image (line_continuous hc hx).continuousAt hz)

theorem contract (h : Radial a a) :
    ∃ (f : I × X → X) (o : X), ContinuousOn f (univ ×ˢ a) ∧
      MapsTo f (univ ×ˢ a) a ∧ (∀ x ∈ a, f (0, x) = x) ∧ (∀ x ∈ a, f (1, x) = o) := by
  obtain ⟨f, o, hc, h0, h1, he⟩ := h
  refine ⟨f, o, hc, ?_, h0, h1⟩
  rintro ⟨t, x⟩ ⟨-, hx⟩
  by_cases ht : t = 0
  · subst t; rwa [h0 x hx]
  · exact he t ht x hx

theorem connection (h : Radial a a) : IsPreconnected a := by
  obtain ⟨f, o, hc, he, h0, h1⟩ := h.contract
  apply isPreconnected_of_forall o
  intro x hx
  exact ⟨range (fun t => f (t, x)), range_subset_iff.mpr (fun t => he ⟨mem_univ t, hx⟩),
    ⟨1, h1 x hx⟩, ⟨0, h0 x hx⟩, isPreconnected_range (line_continuous hc hx)⟩

end Radial

end Radial

/-!
## Hexagon radial contractions
-/

section Ray

open Pants Klein
open scoped unitInterval

/-- Chosen points on ears, used as frame anchors. -/
def dotSeamChart (i : Fin 3) : Pants := seamChart i (0, 0)

private theorem dotSeamChart_domain : (0, 0) ∈ seamDomain :=
  mem_seamDomain (by simpa using width_pos) (by norm_num)

theorem dotSeamChart_edge (i : Fin 3) : dotSeamChart i ∈ edge i :=
  (seamChart_edge i i dotSeamChart_domain).mpr ⟨rfl, rfl⟩

theorem dotSeamChart_interior (i : Fin 3) : dotSeamChart i ∈ interior core :=
  (seamChart_interior i dotSeamChart_domain).mpr (by norm_num)

theorem dotSeamChart_side (i : Fin 3) (b : Bool) : dotSeamChart i ∈ side b :=
  edge_subset_side i b (dotSeamChart_edge i)

/-- Interior of a half, away from ears too. -/
def halfOpen (b : Bool) : Set Pants :=
  interior core ∩ side b ∩ {x | ∀ i, x ∉ edge i}

/-- Generic interpolation in a hexagon. It suffices to check any extra
constraint for points in the side with the right Klein coordinates. -/
private theorem radial_hex (b : Bool) (d e : Set Pants) (v : ℝ × ℝ)
    (hd : d ⊆ core ∩ side b)
    (hv : v ∈ hex) (hv' : ∀ i, q i v < 1)
    (ha : ∀ x ∈ d, ∀ t ∈ Ioc (0:ℝ) 1, ∀ y ∈ interior core ∩ side b,
      (∀ i, q i y.coordinate = (1-t)*q i x.coordinate + t*q i v) → y ∈ e) :
    Radial d e := by
  let f (z : I × Pants) := (1 - (z.1 : ℝ)) • z.2.coordinate + (z.1 : ℝ) • v
  have hc : Continuous f := by
    have h : Continuous (fun z : I × Pants => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h).smul (continuous_pt.comp continuous_snd)).add
      (h.smul continuous_const)
  have hf (z : I × Pants) (hz : z.2 ∈ d) : f z ∈ half :=
    hex_subset_half (convex_hex (hd hz).1 hv (sub_nonneg.mpr z.1.2.2) z.1.2.1
      (sub_add_cancel _ _))
  refine ⟨(panel b ∘ f), panel b v, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_panel b).comp hc.continuousOn fun z hz =>
      half_subset_W (hf z hz.2)
  · intro x hx; simpa [f] using panel_pt (hd hx).2
  · intro x _; simp [f]
  intro t ht x hx
  have tp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (unitInterval.coe_ne_zero.mpr ht).symm
  have hh := hf (t, x) hx
  have hq (i : Fin 3) :
      q i (panel b (f (t, x))).coordinate = (1-t)*q i x.coordinate + (t:ℝ)*q i v := by
    rw [pt_panel _ hh]
    dsimp [f]
    rw [q_add, q_smul, q_smul]
  refine ha x hx t ⟨tp, t.2.2⟩ _ ⟨mem_interior_core.mpr fun i => ?_, panel_mem_side _ hh⟩ hq
  rw [Function.comp_apply, hq]
  calc
    _ < (1-(t:ℝ))*1 + (t:ℝ)*1 :=
      add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (mem_core_iff.mp (hd hx).1 i) (sub_nonneg.mpr t.2.2))
        (mul_lt_mul_of_pos_left (hv' i) tp)
    _ = 1 := by ring

theorem radial_halfOpen (b : Bool) : Radial (core ∩ side b) (halfOpen b) := by
  apply radial_hex b _ _ 0 Subset.rfl zero_mem_hex (by simp [q_zero])
  intro x _ t ht y hy hq
  refine ⟨hy, fun i he => ?_⟩
  change q i y.coordinate = -1 at he
  rw [hq, q_zero, mul_zero, add_zero] at he
  have h := mul_le_mul_of_nonneg_left (x.coordinate_mem.2 i) (sub_nonneg.mpr ht.2)
  rw [he] at h
  linarith only [h, ht.1]

theorem radial_side (b : Bool) : Radial (core ∩ side b) (interior core ∩ side b) :=
  (radial_halfOpen b).mono Subset.rfl inter_subset_left

theorem preconnected_halfOpen (b : Bool) : IsPreconnected (halfOpen b) :=
  ((radial_halfOpen b).mono
    (fun _ hx => ⟨interior_subset hx.1.1, hx.1.2⟩) Subset.rfl).connection

theorem radial_edge (i : Fin 3) : Radial (core ∩ edge i) (interior core ∩ edge i) := by
  apply radial_hex false _ _ (dotSeamChart i).coordinate
    (inter_subset_inter_right _ (edge_subset_side i false))
    (show dotSeamChart i ∈ core from interior_subset (dotSeamChart_interior i))
    (mem_interior_core.mp (dotSeamChart_interior i))
  intro x hx t _ y hy hq
  refine ⟨hy.1, ?_⟩
  change q i y.coordinate = -1
  have hx' : q i x.coordinate = -1 := hx.2
  have hv : q i (dotSeamChart i).coordinate = -1 := dotSeamChart_edge i
  rw [hq, hx', hv]
  ring

/-- Healthy bases: away from the potential drilling arc.
We can use this same dense connected set even on undrilled faces. -/
def coreOffEdge : Set Pants := interior core \ edge 0

theorem isPreconnected_coreOffEdge : IsPreconnected coreOffEdge := by
  have hs (b : Bool) : IsPreconnected (coreOffEdge ∩ side b) :=
    ((radial_halfOpen b).mono (a' := coreOffEdge ∩ side b) (b' := coreOffEdge ∩ side b)
      (fun _ hx => ⟨interior_subset hx.1.1, hx.2⟩)
      (fun _ hx => ⟨⟨hx.1.1, hx.2 0⟩, hx.1.2⟩)).connection
  have hm (b : Bool) : dotSeamChart 2 ∈ coreOffEdge ∩ side b :=
    ⟨⟨dotSeamChart_interior _, Set.disjoint_left.mp
      (disjoint_edge (by decide : (2 : Fin 3) ≠ 0)) (dotSeamChart_edge _)⟩, dotSeamChart_side _ _⟩
  apply isPreconnected_of_forall (dotSeamChart 2)
  intro x hx
  obtain ⟨b, hb⟩ := exists_side x
  exact ⟨_, inter_subset_left, hm b, ⟨hx, hb⟩, hs b⟩

theorem coreOffEdge_dense : core ⊆ closure coreOffEdge := by
  intro x hx
  obtain ⟨b, hb⟩ := exists_side x
  have h : halfOpen b ⊆ coreOffEdge := fun _ hy => ⟨hy.1.1, hy.2 0⟩
  exact closure_mono h ((radial_halfOpen b).dense ⟨hx, hb⟩)

end Ray

/-!
## A half-interval extension rule

We compute frames over an unwrapped circular coordinate directly from
the two frames on its halves. The input `r : Fin 3 → G` prescribes left
jumps between those frames.
-/

section Hat

/-- Closed band around a front (`b=false`) or rear (`b=true`) center. -/
def band (n : ℤ) (b : Bool) : Set ℝ :=
  if b then Icc (n + 1/4) (n + 3/4) else Icc (n - 1/4) (n + 1/4)

/-- Deterministic choice of band; ties go to the front. -/
def cell (t : ℝ) : ℤ := ⌊t + 1/4⌋

def page (t : ℝ) : Bool :=
  decide ((cell t : ℝ) + 1/4 < t)

theorem cell_add (t : ℝ) (n : ℤ) : cell (t + n) = n + cell t := by
  unfold cell
  rw [add_right_comm, Int.floor_add_intCast, add_comm]

theorem page_add (t : ℝ) (n : ℤ) : page (t + n) = page t := by
  simp only [page, cell_add, Int.cast_add, decide_eq_decide]
  constructor <;> intro h <;> linarith only [h]

theorem cell_le (t : ℝ) :
    (cell t : ℝ) ≤ t + 1/4 ∧ t + 1/4 < (cell t : ℝ) + 1 :=
  Int.floor_eq_iff.mp rfl

theorem page_band (t : ℝ) : t ∈ band (cell t) (page t) := by
  rcases cell_le t with ⟨hl, hr⟩
  simp only [band, page, decide_eq_true_eq]
  split <;> constructor <;> linarith

private theorem cell_mono : Monotone cell := by
  intro a b h
  apply Int.floor_mono
  exact add_le_add_left h _

theorem eventually_page_band (t : ℝ) :
    ∀ᶠ u in 𝓝 t, t ∈ band (cell u) (page u) := by
  have he : ∀ᶠ u in 𝓝 t, ∀ n ∈ Icc (cell (t-1)) (cell (t+1)), ∀ b,
      u ∈ band n b → t ∈ band n b := by
    refine (finite_Icc ..).eventually_all.mpr fun n _ => eventually_all.mpr fun b => ?_
    by_cases ht : t ∈ band n b
    · exact Eventually.of_forall fun _ _ => ht
    · have hc : IsClosed (band n b) := by unfold band; split <;> exact isClosed_Icc
      have hu : ∀ᶠ u in 𝓝 t, u ∉ band n b := hc.isOpen_compl.mem_nhds ht
      exact hu.mono fun _ hn hy => False.elim (hn hy)
  have near : ∀ᶠ u in 𝓝 t, u ∈ Ioo (t-1) (t+1) := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [he, near] with u h hu
  exact h _ ⟨cell_mono hu.1.le, cell_mono hu.2.le⟩ _ (page_band u)

variable {G : Type} [Group G]

/-- Period weight for cuff `i`. -/
def period (r : Fin 3 → G) (i : Fin 3) : G :=
  r (i+1) * (r (i-1))⁻¹

theorem period_mul (r : Fin 3 → G) :
    period r 0 * period r 1 * period r 2 = 1 := by
  change r 1 * (r 2)⁻¹ * (r 2 * (r 0)⁻¹) * (r 0 * (r 1)⁻¹) = 1
  group

theorem period_trivial {r : Fin 3 → G} (h : ∀ i, period r i = 1) (h2 : r 2 = 1)
    (i : Fin 3) : r i = 1 := by
  have h0 : r 2 * (r 0)⁻¹ = 1 := h 1
  have h1 : r 1 * (r 2)⁻¹ = 1 := h 0
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl|rfl|rfl
  · simpa [h2] using h0
  · simpa [h2] using h1
  · exact h2

variable (r : Fin 3 → G) (i : Fin 3)

def factor (n : ℤ) (b : Bool) : G :=
  period r i ^ n * (if b then r (i+1) else 1)

def hat (t : ℝ) (h : Bool → G) : G :=
  factor r i (cell t) (page t) * h (page t)

theorem hat_add (t : ℝ) (n : ℤ) (h : Bool → G) :
    hat r i (t + n) h = period r i ^ n * hat r i t h := by
  simp only [hat, cell_add, page_add, factor, zpow_add, mul_assoc]

theorem hat_front (n : ℤ) (t : ℝ) (h : Bool → G) (ht : t ∈ band n false) :
    hat r i t h = period r i ^ n * h false := by
  change (n : ℝ) - 1/4 ≤ t ∧ t ≤ n + 1/4 at ht
  have hc : cell t = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hp : page t = false := by simpa [page, hc] using ht.2
  simp [hat, hc, hp, factor]

theorem hat_front_zero (t : ℝ) (h : Bool → G) (ht : |t| ≤ 1/4) :
    hat r i t h = h false := by
  have ht' : t ∈ band 0 false := by simpa [band] using abs_le.mp ht
  simpa using hat_front r i 0 t h ht'

/-- Formula on every closed band. Adjacent formulas match if the
jumps at the two possible overlap endpoints are correct. -/
theorem hat_band (n : ℤ) (b : Bool) (t : ℝ) (h : Bool → G)
    (ht : t ∈ band n b)
    (hp : t = n + 1/4 → h false = r (i+1) * h true)
    (hm : t = n + 3/4 → h false = r (i-1) * h true) :
    hat r i t h = factor r i n b * h b := by
  cases b
  · rw [hat_front r i _ _ _ ht]
    simp [factor]
  change (n : ℝ) + 1/4 ≤ t ∧ t ≤ n + 3/4 at ht
  rcases ht.1.eq_or_lt with hlo | hlo
  · have hf : t ∈ band n false := by
      change (n : ℝ) - 1/4 ≤ t ∧ _
      exact ⟨by linarith, hlo.ge⟩
    rw [hat_front r i _ _ _ hf, hp hlo.symm]
    simp [factor, mul_assoc]
  rcases ht.2.eq_or_lt with hhi | hhi
  · have hf : t ∈ band (n+1) false := by
      change ((n+1 : ℤ) : ℝ) - 1/4 ≤ t ∧ t ≤ ((n+1 : ℤ) : ℝ) + 1/4
      push_cast
      constructor <;> linarith
    rw [hat_front r i _ _ _ hf, hm hhi, zpow_add, zpow_one]
    simp [factor, period, mul_assoc]
  have hc : cell t = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hb : page t = true := by simpa [page, hc] using hlo
  rw [hat, hc, hb]

theorem hat_pos_half (h : Bool → G) :
    hat r i (1/2) h = r (i+1) * h true := by
  rw [hat_band r i 0 true]
  · simp [factor]
  · norm_num [band]
  · norm_num
  · norm_num

theorem hat_neg_half (h : Bool → G) :
    hat r i (-(1/2)) h = r (i-1) * h true := by
  rw [hat_band r i (-1) true]
  · simp [factor, period]
  · norm_num [band]
  · norm_num
  · norm_num

theorem hat_trivial (hr : ∀ j, r j = 1) (t : ℝ) (h : Bool → G) :
    hat r i t h = h (page t) := by
  simp [hat, factor, period, hr]

variable {r}

theorem commute_period {g : G} (h : ∀ j, Commute (r j) g) :
    Commute (period r i) g :=
  (h _).mul_left (h _).inv_left

theorem commute_factor {g : G} (n : ℤ) (b : Bool) (h : ∀ j, Commute (r j) g) :
    Commute (factor r i n b) g := by
  apply Commute.mul_left ((commute_period i h).zpow_left _)
  split
  · exact h _
  · exact Commute.one_left _

theorem commute_periods {s : Fin 3 → G} (j : Fin 3)
    (h : ∀ u v, Commute (r u) (s v)) :
    Commute (period r i) (period s j) :=
  commute_period i fun _ => (commute_period j fun _ => (h _ _).symm).symm

theorem hat_comm {s : Fin 3 → G} (j : Fin 3) (t u : ℝ) (f : Bool → Bool → G)
    (h : ∀ a b, Commute (r a) (s b)) :
    hat r i t (fun a => hat s j u (f a)) =
      hat s j u (fun b => hat r i t (fun a => f a b)) := by
  unfold hat
  refine Commute.left_comm (commute_factor i _ _ fun a => ?_) _
  exact (commute_factor j _ _ fun b => (h a b).symm).symm

end Hat

/-!
## Horizontal extension on unwrapped cuffs
-/

section Cuff

open Pants DiscreteConnection
open Klein (width)

/-- Valid cuff arguments inside a closed block. -/
def ribbon : Set (ℝ × ℝ) := {x | x.1 ∈ Ico 0 width}

theorem ribbon_width {x : ℝ × ℝ} (hx : x ∈ ribbon) : |x.1| < width :=
  (abs_of_nonneg hx.1).symm ▸ hx.2

theorem ribbon_core (i : Fin 3) {x : ℝ × ℝ} (hx : x ∈ ribbon) :
    cuffL i x ∈ core :=
  (cuff_core i (ribbon_width hx)).mpr hx.1

theorem continuousOn_ribbon (i : Fin 3) : ContinuousOn (cuffL i) ribbon := by
  intro x hx
  exact (continuousAt_cuffL i (ribbon_width hx)).continuousWithinAt

def raw (i : Fin 3) (x : ℝ × ℝ) : ℝ := x.2 + mark i

private theorem mod_eq {x y : ℝ} (n : ℤ) (h : x = y + n) :
    (x : UnitAddCircle) = ↑y := by rw [h]; simp

theorem band_side (i : Fin 3) {x : ℝ × ℝ} (hx : x ∈ ribbon)
    {n : ℤ} {b : Bool} (ht : raw i x ∈ band n b) :
    cuffL i x ∈ side b := by
  rw [cuffL, cuff_side i b (ribbon_width hx)]
  cases b with
  | false =>
    change (n : ℝ) - 1/4 ≤ raw i x ∧ raw i x ≤ n + 1/4 at ht
    refine ⟨raw i x - n, abs_le.mpr ⟨by linarith, by linarith⟩, mod_eq n ?_⟩
    simp [cAngle, raw]; ring
  | true =>
    change (n : ℝ) + 1/4 ≤ raw i x ∧ raw i x ≤ n + 3/4 at ht
    refine ⟨1/2 - (raw i x - n), abs_le.mpr ⟨by linarith, by linarith⟩, mod_eq n ?_⟩
    simp [cAngle, raw]; ring

theorem page_side (i : Fin 3) {x : ℝ × ℝ} (hx : x ∈ ribbon) :
    cuffL i x ∈ side (page (raw i x)) :=
  band_side i hx (page_band _)

theorem side_front (i : Fin 3) {x : ℝ × ℝ} (hx : x ∈ ribbon)
    (ha : |raw i x| ≤ 1/4) : cuffL i x ∈ side false := by
  apply band_side i hx (n := 0)
  simpa [band] using abs_le.mp ha

variable {G : Type} [Group G]

def CompatibleOnEdges (r : Fin 3 → G) (p : Pants) (h : Bool → G) : Prop :=
  ∀ j, p ∈ edge j → h false = r j * h true

theorem CompatibleOnEdges.hat_eq {r : Fin 3 → G} {i : Fin 3} {x : ℝ × ℝ} {h : Bool → G}
    (hr : CompatibleOnEdges r (cuffL i x) h) (hx : x ∈ ribbon)
    {n : ℤ} {b : Bool} (ht : raw i x ∈ band n b) :
    hat r i (raw i x) h = factor r i n b * h b := by
  apply hat_band _ _ _ _ _ _ ht
  · intro he
    apply hr
    rw [cuffL, cuff_edge i _ (ribbon_width hx)]
    refine Or.inl ⟨rfl, mod_eq n ?_⟩
    unfold raw at he
    linarith
  · intro he
    apply hr
    rw [cuffL, cuff_edge i _ (ribbon_width hx)]
    refine Or.inr ⟨rfl, mod_eq (n+1) ?_⟩
    push_cast
    unfold raw at he
    linarith

variable {X : Type} [TopologicalSpace X]

/-- The extension is horizontal, provided both frames are horizontal on
their (closed, overlapping) patches, and have the prescribed jumps. -/
theorem horizontal_hat {A : X → X → G} {s : Set X}
    (f : X → ℝ × ℝ) (r : Fin 3 → G) (i : Fin 3) (h : X → Bool → G)
    (hf : ContinuousOn f s) (hf' : MapsTo f s ribbon)
    (hr : ∀ x ∈ s, CompatibleOnEdges r (cuffL i (f x)) (h x))
    (hh : ∀ b, Horizontal A (s ∩ {x | cuffL i (f x) ∈ side b}) (fun x => h x b)) :
    Horizontal A s (fun x => hat r i (raw i (f x)) (h x)) := by
  intro x hx
  have hc : ContinuousWithinAt (fun y => raw i (f y)) s x :=
    (hf x hx).snd.add continuousWithinAt_const
  have he : ∀ᶠ y in 𝓝[s] x, ∀ b,
      cuffL i (f x) ∈ side b → cuffL i (f y) ∈ side b →
      h x b * A x y = h y b := by
    refine eventually_all.mpr fun b => ?_
    by_cases hx' : cuffL i (f x) ∈ side b
    · have hev := hh b x ⟨hx, hx'⟩
      rw [eventually_nhdsWithin_iff] at hev ⊢
      exact hev.mono fun _ ht hy _ hy' => ht ⟨hy, hy'⟩
    · exact Eventually.of_forall fun _ hc' => False.elim (hx' hc')
  filter_upwards [he, hc.eventually (eventually_page_band _), self_mem_nhdsWithin]
    with y hxy hb hy
  rw [(hr x hx).hat_eq (hf' hx) hb,
      (hr y hy).hat_eq (hf' hy) (page_band _), mul_assoc,
      hxy _ (band_side i (hf' hx) hb) (page_side i (hf' hy))]

end Cuff

/-!
## Four horizontal frames on a block

Choose frames over the four products of halves, normalizing them to
agree at a common anchor. Analyze their jumps on overlaps. Extend
the frames over unwrapped cuffs.
-/

section Cloth

open Pants DiscreteConnection

local notation "Pair" => Pants × Pants

variable {G : Type} [Group G]

/-- Domains on a block include its interior and might arbitrarily
include or exclude points of its boundary. -/
def BetweenCoreProducts (B : Set (Pair)) : Prop :=
  (interior core ×ˢ interior core ⊆ B) ∧ (B ⊆ core ×ˢ core)

def anchor : Pair := (dotSeamChart 2, dotSeamChart 2)

/-- Four normalized frames for the given transport. -/
structure HorizontalSection (B : Set (Pair)) (A : (Pair) → (Pair) → G) where
  sandwich : BetweenCoreProducts B
  sectionMap : Bool → Bool → (Pair) → G
  horizontal (a b) : Horizontal A (B ∩ side a ×ˢ side b) (sectionMap a b)
  norm (a b) : sectionMap a b anchor = sectionMap false false anchor

variable {B : Set (Pair)}

theorem BetweenCoreProducts.radial (hB : BetweenCoreProducts B) {s t : Set Pants}
    (hs : Radial (core ∩ s) (interior core ∩ s))
    (ht : Radial (core ∩ t) (interior core ∩ t)) :
    let d := B ∩ s ×ˢ t; Radial d d :=
  (hs.prod ht).mono
    (fun _ hx => ⟨⟨(hB.2 hx.1).1, hx.2.1⟩, ⟨(hB.2 hx.1).2, hx.2.2⟩⟩)
    (fun _ hx => ⟨hB.1 ⟨hx.1.1, hx.2.1⟩, hx.1.2, hx.2.2⟩)

variable {A : (Pair) → (Pair) → G}

namespace HorizontalSection

def scale (C : HorizontalSection B A) (g : G) : HorizontalSection B A where
  sandwich := C.sandwich
  sectionMap := fun a b x => g * C.sectionMap a b x
  horizontal a b := (C.horizontal a b).const_mul _
  norm a b := by rw [C.norm a b]

theorem nonempty (hB : BetweenCoreProducts B) (hA : Flat A B) :
    Nonempty (HorizontalSection B A) := by
  have ex (a b : Bool) : ∃ p, Horizontal A (B ∩ side a ×ˢ side b) p ∧ p anchor = 1 := by
    obtain ⟨f, o, hc, hm, h0, h1⟩ := (hB.radial (radial_side a) (radial_side b)).contract
    obtain ⟨p, hp⟩ := (hA.mono inter_subset_left).contract f o hc hm h0 h1
    exact hp.normalize anchor 1
  choose h hh hn using ex
  exact ⟨⟨hB, h, hh, fun a b => by rw [hn, hn]⟩⟩

theorem prescribe (hB : BetweenCoreProducts B) (hA : Flat A B) (a b : Bool) (x : Pair) (g : G) :
    ∃ C : HorizontalSection B A, C.sectionMap a b x = g := by
  obtain ⟨C⟩ := nonempty hB hA
  exact ⟨C.scale (g / C.sectionMap a b x), div_mul_cancel _ _⟩

variable (C : HorizontalSection B A)

/-- Reverse the order of the pants factors. -/
def swap : HorizontalSection (Prod.swap ⁻¹' B) (pull A Prod.swap) where
  sandwich := ⟨fun _ hx => C.sandwich.1 ⟨hx.2, hx.1⟩,
    fun _ hx => ⟨(C.sandwich.2 hx).2, (C.sandwich.2 hx).1⟩⟩
  sectionMap a b x := C.sectionMap b a x.swap
  horizontal a b := (C.horizontal b a).pull continuous_swap.continuousOn fun _ hx => ⟨hx.1, hx.2.2, hx.2.1⟩
  norm a b := C.norm b a

/-! ### Jumps -/

def r (i : Fin 3) : G :=
  C.sectionMap false false (dotSeamChart i, dotSeamChart 2) / C.sectionMap true false (dotSeamChart i, dotSeamChart 2)

def s : Fin 3 → G := C.swap.r

theorem r_two : C.r 2 = 1 := by
  change C.sectionMap false false anchor / C.sectionMap true false anchor = 1
  rw [C.norm true false, div_self']

theorem s_two : C.s 2 = 1 := C.swap.r_two

include C in
private theorem pair_mem (i j : Fin 3) :
    (dotSeamChart i, dotSeamChart j) ∈ B :=
  C.sandwich.1 ⟨dotSeamChart_interior _, dotSeamChart_interior _⟩

private theorem ratio_edge (i : Fin 3) (b : Bool) {z : Pair}
    (hz : z ∈ B) (hx : z.1 ∈ edge i) (hy : z.2 ∈ side b) :
    C.sectionMap false b z / C.sectionMap true b z =
      C.sectionMap false b (dotSeamChart i, dotSeamChart 2) / C.sectionMap true b (dotSeamChart i, dotSeamChart 2) := by
  have hc := (C.sandwich.radial (radial_edge i) (radial_side b)).connection
  have hh (a : Bool) : Horizontal A (B ∩ edge i ×ˢ side b) (C.sectionMap a b) :=
    (C.horizontal a b).mono fun _ h => ⟨h.1, edge_subset_side i a h.2.1, h.2.2⟩
  exact (hh false).div_eq (hh true) hc ⟨hz, hx, hy⟩
    ⟨C.pair_mem _ _, dotSeamChart_edge i, dotSeamChart_side _ _⟩

private theorem agree_two (a b : Bool) {z : Pair}
    (hz : z ∈ B) (hx : z.1 ∈ edge 2) (hy : z.2 ∈ side b) :
    C.sectionMap a b z = C.sectionMap false b z := by
  cases a
  · rfl
  · symm
    apply div_eq_one.mp
    rw [C.ratio_edge 2 b hz hx hy]
    change C.sectionMap false b anchor / C.sectionMap true b anchor = 1
    rw [C.norm false b, C.norm true b, div_self']

theorem edge_fst (i : Fin 3) (b : Bool) {z : Pair}
    (hz : z ∈ B) (hx : z.1 ∈ edge i) (hy : z.2 ∈ side b) :
    C.sectionMap false b z = C.r i * C.sectionMap true b z := by
  have he (a : Bool) : C.sectionMap a b (dotSeamChart i, dotSeamChart 2) = C.sectionMap a false (dotSeamChart i, dotSeamChart 2) :=
    C.swap.agree_two b a (z := (dotSeamChart 2, dotSeamChart i))
      (C.pair_mem i 2) (dotSeamChart_edge _) (dotSeamChart_side _ _)
  apply eq_mul_of_div_eq
  rw [C.ratio_edge i b hz hx hy, he false, he true]
  rfl

theorem edge_snd (j : Fin 3) (a : Bool) {z : Pair}
    (hz : z ∈ B) (hx : z.1 ∈ side a) (hy : z.2 ∈ edge j) :
    C.sectionMap a false z = C.s j * C.sectionMap a true z :=
  C.swap.edge_fst j a (z := z.swap) hz hy hx

theorem commute (i j : Fin 3) : Commute (C.r i) (C.s j) := by
  have hz := C.pair_mem i j
  have h₁ (b : Bool) := C.edge_fst i b hz (dotSeamChart_edge _) (dotSeamChart_side _ _)
  have h₂ (a : Bool) := C.edge_snd j a hz (dotSeamChart_side _ _) (dotSeamChart_edge _)
  apply mul_right_cancel (b := C.sectionMap true true (dotSeamChart i, dotSeamChart j))
  rw [mul_assoc, mul_assoc, ← h₂, ← h₁, ← h₁, ← h₂]

/-! ### Cuff frames -/

def firstSection (i : Fin 3) (b : Bool) (x : ℝ × ℝ) (y : Pants) : G :=
  hat C.r i (raw i x) (fun a => C.sectionMap a b (cuffL i x, y))

def secondSection (j : Fin 3) (a : Bool) (x : Pants) (y : ℝ × ℝ) : G :=
  hat C.s j (raw j y) (fun b => C.sectionMap a b (x, cuffL j y))

def cornerSection (i j : Fin 3) (x y : ℝ × ℝ) : G :=
  hat C.r i (raw i x) (fun a => C.secondSection j a (cuffL i x) y)

theorem cornerSection_alt (i j : Fin 3) (x y : ℝ × ℝ) :
    C.cornerSection i j x y = hat C.s j (raw j y) (fun b => C.firstSection i b x (cuffL j y)) :=
  hat_comm i j _ _ (fun a b => C.sectionMap a b (cuffL i x, cuffL j y)) C.commute

private theorem ready_secondSection (j : Fin 3) (x : Pants) (y : ℝ × ℝ)
    (hy : y ∈ ribbon) (hz : (x, cuffL j y) ∈ B) :
    CompatibleOnEdges C.r x (fun a => C.secondSection j a x y) := by
  intro i hx
  dsimp only [secondSection, hat]
  rw [C.edge_fst i _ hz hx (page_side _ hy)]
  exact (commute_factor j _ _ fun k => (C.commute i k).symm).left_comm _

variable {X : Type} [TopologicalSpace X] {d : Set X}

theorem horizontal_firstSection (i : Fin 3) (b : Bool) (x : X → ℝ × ℝ) (y : X → Pants)
    (hxc : ContinuousOn x d) (hyc : ContinuousOn y d)
    (hm : ∀ z ∈ d, x z ∈ ribbon ∧ y z ∈ side b ∧ (cuffL i (x z), y z) ∈ B) :
    Horizontal (pull A (fun z => (cuffL i (x z), y z))) d (fun z => C.firstSection i b (x z) (y z)) := by
  have hx : MapsTo x d ribbon := fun _ hz => (hm _ hz).1
  have hc := ((continuousOn_ribbon i).comp' hxc hx).prodMk hyc
  refine horizontal_hat x C.r i (fun z a => C.sectionMap a b (cuffL i (x z), y z)) hxc hx ?_ ?_
  · intro z hz j hj
    exact C.edge_fst j b (hm z hz).2.2 hj (hm z hz).2.1
  · intro a
    exact (C.horizontal a b).pull (hc.mono inter_subset_left)
      fun _ hz => ⟨(hm _ hz.1).2.2, hz.2, (hm _ hz.1).2.1⟩

theorem horizontal_secondSection (j : Fin 3) (a : Bool) (x : X → Pants) (y : X → ℝ × ℝ)
    (hxc : ContinuousOn x d) (hyc : ContinuousOn y d)
    (hm : ∀ z ∈ d, x z ∈ side a ∧ y z ∈ ribbon ∧ (x z, cuffL j (y z)) ∈ B) :
    Horizontal (pull A (fun z => (x z, cuffL j (y z)))) d (fun z => C.secondSection j a (x z) (y z)) :=
  C.swap.horizontal_firstSection j a y x hyc hxc fun _ hz =>
    ⟨(hm _ hz).2.1, (hm _ hz).1, (hm _ hz).2.2⟩

theorem horizontal_cornerSection (i j : Fin 3) (x y : X → ℝ × ℝ)
    (hxc : ContinuousOn x d) (hyc : ContinuousOn y d)
    (hm : ∀ z ∈ d, x z ∈ ribbon ∧ y z ∈ ribbon ∧ (cuffL i (x z), cuffL j (y z)) ∈ B) :
    Horizontal (pull A (fun z => (cuffL i (x z), cuffL j (y z)))) d
      (fun z => C.cornerSection i j (x z) (y z)) := by
  have hx : MapsTo x d ribbon := fun _ hz => (hm _ hz).1
  refine horizontal_hat x C.r i (fun z a => C.secondSection j a (cuffL i (x z)) (y z)) hxc hx ?_ ?_
  · exact fun _ hz => C.ready_secondSection _ _ _ (hm _ hz).2.1 (hm _ hz).2.2
  · intro a
    exact C.horizontal_secondSection j a _ _
      (((continuousOn_ribbon i).comp' hxc hx).mono inter_subset_left)
      (hyc.mono inter_subset_left)
      fun _ hz => ⟨hz.2, (hm _ hz.1).2.1, (hm _ hz.1).2.2⟩

private theorem cuffL_add (i : Fin 3) (p a : ℝ) (m : ℤ) :
    cuffL i (p, a+m) = cuffL i (p, a) := by
  simp [cuffL]

private theorem raw_add (i : Fin 3) (p a : ℝ) (m : ℤ) :
    raw i (p, a+m) = raw i (p, a) + m :=
  add_right_comm _ _ _

theorem cornerSection_period (i j : Fin 3) (p a q b : ℝ) (m n : ℤ) :
    C.cornerSection i j (p, a+m) (q, b+n) =
      period C.r i ^ m * period C.s j ^ n * C.cornerSection i j (p, a) (q, b) := by
  rw [cornerSection, cuffL_add, raw_add, hat_add, ← cornerSection, mul_assoc]
  rw [C.cornerSection_alt, cuffL_add, raw_add, hat_add, ← C.cornerSection_alt]

theorem cornerSection_firstSection (i j : Fin 3) (x y : ℝ × ℝ) (h : |raw j y| ≤ 1/4) :
    C.cornerSection i j x y = C.firstSection i false x (cuffL j y) := by
  rw [C.cornerSection_alt, hat_front_zero _ _ _ _ h]

theorem cornerSection_secondSection (i j : Fin 3) (x y : ℝ × ℝ) (h : |raw i x| ≤ 1/4) :
    C.cornerSection i j x y = C.secondSection j false (cuffL i x) y :=
  hat_front_zero _ _ _ _ h

theorem prescribe_secondSection (hB : BetweenCoreProducts B) (hA : Flat A B)
    (j : Fin 3) (a : Bool) (x : Pants) (y : ℝ × ℝ) (hy : |raw j y| ≤ 1/4) (g : G) :
    ∃ C : HorizontalSection B A, C.secondSection j a x y = g := by
  obtain ⟨C, hC⟩ := prescribe hB hA a false (x, cuffL j y) g
  refine ⟨C, ?_⟩
  rw [secondSection, hat_front_zero _ _ _ _ hy]
  exact hC

end HorizontalSection

/-! ### Descent on a block -/

/-- Horizontal sections can be constructed on members of a finite
relatively closed cover. -/
theorem horizontal_cover {X ι : Type} [TopologicalSpace X] [Finite ι]
    {A' : X → X → G} {d : Set X} {p : X → G} (u : ι → Set X)
    (hclosed : ∀ i, IsClosed (u i)) (hcover : ∀ x ∈ d, ∃ i, x ∈ u i)
    (h : ∀ i, Horizontal A' (d ∩ u i) p) :
    Horizontal A' d p := by
  intro x hx
  have he : ∀ᶠ y in 𝓝[d] x, ∀ i, y ∈ u i → p x * A' x y = p y := by
    apply eventually_all.mpr
    intro i
    by_cases hx' : x ∈ u i
    · rw [eventually_nhdsWithin_iff]
      exact (eventually_nhdsWithin_iff.mp (h i x ⟨hx, hx'⟩)).mono
        fun _ hy hd hu => hy ⟨hd, hu⟩
    · have hn : ∀ᶠ y in 𝓝[d] x, y ∉ u i :=
        mem_nhdsWithin_of_mem_nhds ((hclosed i).isOpen_compl.mem_nhds hx')
      exact hn.mono fun _ hn' hy => False.elim (hn' hy)
  filter_upwards [he, self_mem_nhdsWithin] with y hy hd
  obtain ⟨i, hi⟩ := hcover y hd
  exact hy i hi

namespace HorizontalSection

variable (C : HorizontalSection B A)

def HasTrivialHolonomies : Prop :=
  (∀ i, C.r i = 1) ∧ (∀ j, C.s j = 1)

theorem trivialHolonomies_of_period (hr : ∀ i, period C.r i = 1) (hs : ∀ j, period C.s j = 1) :
    C.HasTrivialHolonomies :=
  ⟨period_trivial hr C.r_two, period_trivial hs C.s_two⟩

def sewn (z : Pair) : G :=
  C.sectionMap (Classical.choose z.1.foldHeight_mem) (Classical.choose z.2.foldHeight_mem) z

private theorem agree (hr : ∀ i, C.r i = 1)
    (a a' b : Bool) {z : Pair} (hz : z ∈ B) (hx : z.1 ∈ side a)
    (hx' : z.1 ∈ side a') (hy : z.2 ∈ side b) :
    C.sectionMap a b z = C.sectionMap a' b z := by
  have he (i) (hi : z.1 ∈ edge i) : C.sectionMap false b z = C.sectionMap true b z := by
    rw [C.edge_fst i b hz hi hy, hr, one_mul]
  cases a <;> cases a'
  · rfl
  · obtain ⟨i, hi⟩ := (side_other hx).mp hx'
    exact he i hi
  · obtain ⟨i, hi⟩ := (side_other hx).mp hx'
    exact (he i hi).symm
  · rfl

theorem sewn_eq (hp : C.HasTrivialHolonomies)
    (a b : Bool) {z : Pair} (hz : z ∈ B)
    (hx : z.1 ∈ side a) (hy : z.2 ∈ side b) :
    C.sewn z = C.sectionMap a b z := by
  let c := Classical.choose z.1.foldHeight_mem
  let d := Classical.choose z.2.foldHeight_mem
  have hc : z.1 ∈ side c := Classical.choose_spec z.1.foldHeight_mem
  have hd : z.2 ∈ side d := Classical.choose_spec z.2.foldHeight_mem
  exact (C.agree hp.1 c a d hz hc hx hd).trans
    (C.swap.agree hp.2 d b a (z := z.swap) hz hd hy hx)

theorem horizontal_sewn (hp : C.HasTrivialHolonomies) : Horizontal A B C.sewn := by
  apply horizontal_cover (fun i : Bool × Bool => side i.1 ×ˢ side i.2)
  · exact fun _ => (isClosed_side _).prod (isClosed_side _)
  · intro z _
    obtain ⟨a, ha⟩ := exists_side z.1
    obtain ⟨b, hb⟩ := exists_side z.2
    exact ⟨(a, b), ha, hb⟩
  · exact fun i => (C.horizontal i.1 i.2).congr fun _ hz =>
      C.sewn_eq hp _ _ hz.1 hz.2.1 hz.2.2

theorem sewn_firstSection (hp : C.HasTrivialHolonomies)
    (i : Fin 3) (b : Bool) (x : ℝ × ℝ) (y : Pants)
    (hx : x ∈ ribbon) (hy : y ∈ side b) (hz : (cuffL i x, y) ∈ B) :
    C.sewn (cuffL i x, y) = C.firstSection i b x y := by
  rw [firstSection, hat_trivial _ _ hp.1]
  exact C.sewn_eq hp _ _ hz (page_side i hx) hy

theorem sewn_secondSection (hp : C.HasTrivialHolonomies)
    (j : Fin 3) (a : Bool) (x : Pants) (y : ℝ × ℝ)
    (hx : x ∈ side a) (hy : y ∈ ribbon) (hz : (x, cuffL j y) ∈ B) :
    C.sewn (x, cuffL j y) = C.secondSection j a x y := by
  rw [secondSection, hat_trivial _ _ hp.2]
  exact C.sewn_eq hp _ _ hz hx (page_side j hy)

end HorizontalSection

end Cloth

end Yamabe.Surgery.FrameHolonomy

end

end

end OAI
