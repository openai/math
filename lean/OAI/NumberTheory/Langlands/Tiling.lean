module

public import OAI.NumberTheory.Langlands.CubeChart.Cube
public import OAI.NumberTheory.Langlands.Jordan
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Nets and packings in offset space

In a cube chart we can pack and cover a Jordan mask at asymptotically exact cost.
The net result concerns a more delicate variant (Paper 4, discussion in
`box:generate` after Lemma `box:generate-grid`). At the fastest scale we get
a net that can also be split into sub-nets at any of finitely many slower
scales, all still asymptotically exact (uniformly, and covering also a shrinking
collar), and the number of sub-nets does not depend on the mask.

Use via `[Plaque.Tiling]`; closure in `TilingProof`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace CubeChart

/-- A finite list of centers. -/
structure Cloud (H : Type) where
  n : ℕ
  center : Fin n → H

def stride (fast side : ℝ) : ℕ := max 1 ⌊side / fast⌋₊

def branches (d : ℕ) (fast side : ℝ) : ℕ :=
  stride fast side ^ d

lemma branches_pos (d : ℕ) (fast side : ℝ) : 0 < branches d fast side :=
  pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)) _

@[simp]
lemma branches_self (d : ℕ) (fast : ℝ) : branches d fast fast = 1 := by
  by_cases h : fast = 0
  · simp [branches,stride,h]
  · simp [branches,stride,h]

/-- A multi-resolution cloud with a partition into branches for each scale. -/
structure Net (H : Type) (d : ℕ) {T : Type} (fast : ℝ) (side : T → ℝ)
    extends Cloud H where
  branch (t : T) : Fin n → Fin (branches d fast (side t))

variable {H : Type} {d : ℕ} {T : Type} {fast : ℝ} {side : T → ℝ}

def Net.count (N : Net H d fast side) (t : T) (b : Fin (branches d fast (side t))) : ℕ :=
  (Finset.univ.filter fun k => N.branch t k = b).card

variable [Group H] (C : CubeChart H d)

/-- The geometric conditions at one index. The net covers a collar,
even after restricting to any one branch, with the cubes centered on
the left and of exactly the requested side length. -/
structure Fits (s : Set H) (slow : ℝ) (N : Net H d fast side) : Prop where
  mem (k) : N.center k ∈ s * C.cube (10 * slow)
  cover (t : T) (b) (x) (hx : x ∈ s * C.cube (4 * slow)) :
    ∃ k, N.branch t k = b ∧ (N.center k)⁻¹ * x ∈ C.cube (side t)

/-- An auxiliary net for the collar itself, thickened (without a splitting condition). -/
structure Edge (s : Set H) (slow ℓ : ℝ) (P : Cloud H) : Prop where
  mem (k) : P.center k ∈ s * C.cube (20 * slow)
  cover (x) (hx : x ∈ ((s * C.cube (10 * slow)) \ s) * C.cube (4 * slow)) :
    ∃ k, (P.center k)⁻¹ * x ∈ C.cube ℓ

variable [TopologicalSpace H] [MeasurableSpace H]

/-- Asymptotically exact covering cost, including for null masks. -/
def Cover (ν : Measure H) (Ω : Jordan ν) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ ℓ in 𝓝[>] 0, ∃ P : Cloud H,
    |P.n * C.mass ℓ - ν.real Ω| ≤ ε ∧
    (∀ k, P.center k ∈ (Ω : Set H) * C.cube (2 * ℓ)) ∧
    ∀ x ∈ Ω, ∃ k, (P.center k)⁻¹ * x ∈ C.cube ℓ

/-- Asymptotically exact packing. To get margin, use it at slightly larger side. -/
def Pack (ν : Measure H) (Ω : Jordan ν) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ ℓ in 𝓝[>] 0, ∃ P : Cloud H,
    |P.n * C.mass ℓ - ν.real Ω| ≤ ε ∧
    (∀ k, P.center k • C.cube ℓ ⊆ interior (Ω : Set H)) ∧
    Pairwise (fun k k' => Disjoint (P.center k • C.cube ℓ) (P.center k' • C.cube ℓ))

/-- Simultaneous net for finitely many scales. One scale is the finest, and is
required to be asymptotically smaller than every other scale. `slow` needn't
occur among the scales and gives a bound for them all. -/
def Nets (ν : Measure H) (Ω : Jordan ν) : Prop :=
  ∀ {I T : Type} [Finite T] (l : Filter I) (f : T) (side : I → T → ℝ) (slow : I → ℝ),
    Tendsto slow l (𝓝[>] 0) →
    (∀ t, ∀ᶠ i in l, 0 < side i t ∧ side i t ≤ slow i) →
    (∀ t, t ≠ f → Tendsto (fun i => side i f / side i t) l (𝓝 0)) →
    ∃ N : (i : I) → Net H d (side i f) (side i),
      (∀ᶠ i in l, C.Fits Ω (slow i) (N i)) ∧
      Tendsto (fun i => (N i).n * C.mass (side i f)) l (𝓝 (ν.real Ω)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t b,
        |(N i).count t b * C.mass (side i t) - ν.real Ω| ≤ ε

/-- The outer collar can itself be covered at negligible cost. -/
def Boundary (ν : Measure H) (Ω : Jordan ν) : Prop :=
  ∀ {I : Type} (l : Filter I) (side slow : I → ℝ),
    Tendsto slow l (𝓝[>] 0) →
    (∀ᶠ i in l, 0 < side i ∧ side i ≤ slow i) →
    ∃ P : I → Cloud H,
      (∀ᶠ i in l, C.Edge Ω (slow i) (side i) (P i)) ∧
      Tendsto (fun i => (P i).n * C.mass (side i)) l (𝓝 0)

structure Tiles (ν : Measure H) : Prop where
  cover (Ω) : C.Cover ν Ω
  pack (Ω) : C.Pack ν Ω
  nets (Ω) : C.Nets ν Ω
  boundary (Ω) : C.Boundary ν Ω

end CubeChart

class Plaque.Tiling : Prop where
  tiles {H : Type} {d : ℕ} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
      [MeasurableSpace H] [BorelSpace H]
      {C : CubeChart H d} {ν : Measure H} [ν.IsHaarMeasure] :
    C.OK ν → C.Tiles ν
  density {H : Type} {d : ℕ} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
      [MeasurableSpace H] [BorelSpace H]
      {C : CubeChart H d} (h : C.Local) (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun ℓ => ν.real (C.cube ℓ) / ℓ ^ d) (𝓝[>] 0) (𝓝 c)

namespace CubeChart

variable {H : Type} {d : ℕ} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {C : CubeChart H d} [Plaque.Tiling]

lemma Local.exists_density (h : C.Local) (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun ℓ => ν.real (C.cube ℓ) / ℓ ^ d) (𝓝[>] 0) (𝓝 c) :=
  Plaque.Tiling.density h ν

variable {ν : Measure H} [ν.IsHaarMeasure] (ok : C.OK ν) (Ω : Jordan ν)
include ok

lemma OK.pack : C.Pack ν Ω := (Plaque.Tiling.tiles ok).pack Ω

lemma OK.cover : C.Cover ν Ω := (Plaque.Tiling.tiles ok).cover Ω

lemma OK.nets : C.Nets ν Ω := (Plaque.Tiling.tiles ok).nets Ω

lemma OK.boundary : C.Boundary ν Ω := (Plaque.Tiling.tiles ok).boundary Ω

end CubeChart
end OAI.NumberTheory.Langlands

/-!
# Bounds for a cube chart

Small changes of center and comparison with additive cubes.
-/

namespace OAI.NumberTheory.Langlands.CubeChart

open Set Filter Topology
open scoped Pointwise

variable {H : Type} {d : ℕ}

lemma mass_pos (C : CubeChart H d) {a : ℝ} (ha : 0 < a) : 0 < C.mass a :=
  mul_pos C.pos (pow_pos ha d)

namespace Local

variable [Group H] [TopologicalSpace H] {C : CubeChart H d} (h : C.Local)
include h

lemma cube_mem_nhds {a : ℝ} (ha : 0 < a) : C.cube a ∈ 𝓝 1 := by
  filter_upwards [h.test,h.tendsto_coord.norm.eventually
    (gt_mem_nhds (show ‖(0 : Fin d → ℝ)‖ < a/2 by simpa))] with x hx n
  exact hx a n.le

lemma cube_interior :
    ∀ᶠ a in 𝓝 0, ∀ b, a < b → C.cube a ⊆ interior (C.cube b) := by
  filter_upwards [h.bound,h.near_cube h.test.eventually_nhds] with a ha ht b hb x hx
  rw [mem_interior_iff_mem_nhds]
  have sm : ‖C.coord x‖ < b/2 := by linarith [ha x hx]
  filter_upwards [ht x hx, ((h.forward.norm).tendsto x).eventually (gt_mem_nhds sm)]
    with y hy bnd
  exact hy b bnd.le

lemma compact_cube : ∀ᶠ a in 𝓝 0, IsCompact (C.cube a) := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h.backward
  filter_upwards [gt_mem_nhds hr] with a ha
  have k : IsCompact {x : Fin d → ℝ | ‖x‖ ≤ a/2} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : Fin d → ℝ) (a/2)
  exact k.image_of_continuousOn (fun x hx =>
    (hb (by rw [dist_zero_right]; exact lt_of_le_of_lt hx (by linarith))).continuousWithinAt)

variable [IsTopologicalGroup H]

lemma inv_loose (r : ℝ) (hr : 1 < r) :
    ∀ᶠ a in 𝓝[>] 0, (C.cube a)⁻¹ ⊆ C.cube (r*a) := by
  obtain ⟨B,hB,h⟩ := h.inv_cube
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos (sub_pos.mpr hr) hB))] with a ha hi sm
  apply hi.trans (C.cube_mono _)
  linarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ hB).mp sm) (show 0 < a from ha)]

/-- Absorb the cross-term in *either* factor. -/
lemma mul_loose (r : ℝ) (hr : 1 < r) :
    ∀ᶠ z in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      C.cube z.1 * C.cube z.2 ⊆ C.cube (r*z.1 + z.2) ∧
      C.cube z.2 * C.cube z.1 ⊆ C.cube (r*z.1 + z.2) := by
  obtain ⟨B,hB,h⟩ := h.mul_cube
  have t : Tendsto id ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 (0,0)) := by
    rw [nhds_prod_eq]
    exact tendsto_id.mono_right (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  filter_upwards [t.eventually h,((continuous_swap.tendsto _).comp t).eventually h,
    ((continuous_snd.tendsto _).comp t).eventually (gt_mem_nhds (div_pos (sub_pos.mpr hr) hB)),
    tendsto_fst.eventually (eventually_mem_set.mpr self_mem_nhdsWithin)]
    with ⟨a,b⟩ hab hba sm ha
  have hba' := mul_lt_mul_of_pos_right ((lt_div_iff₀ hB).mp (show b < _ from sm))
    (show 0 < a from ha)
  refine ⟨hab.trans (C.cube_mono ?_), hba.trans (C.cube_mono ?_)⟩ <;>
    dsimp <;> linarith

/-- A convenient common bound for recentering, in either order, by a small offset or its
inverse; take `b=o(a)` so the new side is asymptotic to `a`. -/
lemma recenter {I : Type*} {l : Filter I} {a b : I → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) :
    ∀ᶠ i in l,
      let X := C.cube (b i) ∪ (C.cube (b i))⁻¹
      X * C.cube (a i) ⊆ C.cube (a i + 2*b i) ∧
      C.cube (a i) * X ⊆ C.cube (a i + 2*b i) := by
  have t : Tendsto (fun i => 1.25*b i) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff] at hb ⊢
    exact ⟨by simpa using hb.1.const_mul 1.25, hb.2.mono fun _ => mul_pos (show (0:ℝ)<1.25 by norm_num)⟩
  filter_upwards [(t.prodMk ha).eventually (h.mul_loose 1.6 (by norm_num)),
    hb.eventually (h.inv_loose 1.25 (by norm_num)),
    (tendsto_nhdsWithin_iff.mp hb).2] with i h hi pos
  have le := union_subset (C.cube_mono (show b i ≤ 1.25*b i by
    linarith [show 0 < b i from pos])) hi
  change C.cube _ * _ ⊆ C.cube (1.6 * (1.25 * b i) + a i) ∧
    _ ⊆ C.cube (1.6 * (1.25 * b i) + a i) at h
  rw [show 1.6 * (1.25 * b i) + a i = a i + 2*b i by ring] at h
  exact ⟨(mul_subset_mul le Subset.rfl).trans h.1, (mul_subset_mul Subset.rfl le).trans h.2⟩

/-- Displacement compares with chart coordinate distance with arbitrarily good constants. -/
lemma displacement (r : ℝ) (hr : 1 < r) :
    ∀ᶠ z : H × H in 𝓝 (1,1),
      ‖C.coord (z.1⁻¹ * z.2)‖ ≤ r * ‖C.coord z.1 - C.coord z.2‖ ∧
      ‖C.coord z.1 - C.coord z.2‖ ≤ r * ‖C.coord (z.1⁻¹ * z.2)‖ := by
  obtain ⟨B,_,hB⟩ := h.rel
  have t := (h.tendsto_coord.comp (continuous_fst.tendsto (1,(1 : H)))).norm.const_mul B
  have hr' : 0 < r := by linarith
  filter_upwards [hB,
    t.eventually (gt_mem_nhds (show B * ‖(0 : Fin d → ℝ)‖ < r-1 by simpa)),
    t.eventually (gt_mem_nhds (show B * ‖(0 : Fin d → ℝ)‖ < (r-1)/r by
      simp only [norm_zero,mul_zero]; exact div_pos (by linarith) hr'))]
    with z e s t
  rw [norm_sub_rev]
  let X := C.coord (z.1⁻¹ * z.2)
  let Y := C.coord z.2 - C.coord z.1
  change B * ‖C.coord z.1‖ < (r-1)/r at t
  change B * ‖C.coord z.1‖ < r-1 at s
  constructor
  · linarith [norm_sub_norm_le X Y, mul_le_mul_of_nonneg_right s.le (norm_nonneg Y)]
  · have i := norm_sub_norm_le Y X
    rw [norm_sub_rev Y X] at i
    have j := (lt_div_iff₀ hr').mp t
    linarith [mul_le_mul_of_nonneg_right j.le (norm_nonneg Y),
      mul_le_mul_of_nonneg_left (i.trans e) hr'.le]

end Local
end OAI.NumberTheory.Langlands.CubeChart
