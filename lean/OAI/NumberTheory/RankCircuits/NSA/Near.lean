module

public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Near-standard points

`Near x a` expresses convergence of internal `x : Hy A` to a standard `a : A`.
`NS x` expresses existence of such a point. Both are stable under continuous
functions. Compactness implies near-standardness; metric formulations in terms
of infinitesimal distance, and NS iff bounded distance in proper spaces.
Utilities for OAI.NumberTheory.RankCircuits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Filter Topology

variable {A B C : Type*}

@[internal] def hmap (f : A → B) (x : Hy A) : Hy B := ★(f x)
@[internal] def hpair (x : Hy A) (y : Hy B) : Hy (A × B) := ★((x,y))
@[internal] def hmap₂ (f : A → B → C) (x : Hy A) (y : Hy B) : Hy C := ★(f x y)
@[internal] def hdist [Dist A] (x y : Hy A) : ℝˢ := ★(dist x y)

/-- Membership in the enlargement of a standard set. -/
@[internal] def HoldsSet (S : Set A) (x : Hy A) : Prop := ★(x ∈ S)

theorem holdsSet_std (S : Set A) (a : A) : HoldsSet S (std a) ↔ a ∈ S := by
  change _ ↔ Transfer.Use (a ∈ S)
  standardize; rfl

def hyperFilter (x : Hy A) : Filter A where
  sets := {S | HoldsSet S x}
  univ_sets := by
    change HoldsSet Set.univ x
    standardize; trivial
  sets_of_superset := by
    intro S T h k
    change HoldsSet S x at h
    change HoldsSet T x
    standardize with h; exact k h
  inter_sets := by
    intro S T h k
    change HoldsSet S x at h
    change HoldsSet T x at k
    change HoldsSet (S ∩ T) x
    standardize with h k; exact ⟨h,k⟩

theorem mem_hyperFilter {x : Hy A} {S : Set A} : S ∈ hyperFilter x ↔ HoldsSet S x := .rfl

instance (x : Hy A) : (hyperFilter x).NeBot := by
  constructor
  rw [Ne, ← empty_mem_iff_bot, mem_hyperFilter]
  standardize; simp

def hyperUltrafilter (x : Hy A) : Ultrafilter A where
  toFilter := hyperFilter x
  neBot' := inferInstance
  le_of_le := by
    intro g hg le S hS
    by_contra h
    have hc : Sᶜ ∈ hyperFilter x := by
      rw [mem_hyperFilter] at h ⊢
      standardize with h; exact h
    exact Filter.empty_notMem g (by simpa using inter_mem hS (le hc))

theorem hyperFilter_map (f : A → B) (x : Hy A) :
    hyperFilter (hmap f x) = (hyperFilter x).map f := by
  ext S
  rw [mem_map, mem_hyperFilter, mem_hyperFilter]
  standardize; rfl

section Topology

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

def Near (x : Hy A) (a : A) : Prop := hyperFilter x ≤ 𝓝 a

def NS (x : Hy A) : Prop := ∃ a : A, Near x a

variable {x : Hy A} {a : A} {y : Hy B} {b : B}

theorem near_std (a : A) : Near (std a) a :=
  fun _ h => (holdsSet_std ..).mpr (mem_of_mem_nhds h)

theorem ns_std (a : A) : NS (std a) := ⟨a, near_std a⟩

theorem Near.mem (h : Near x a) {S : Set A} (hS : S ∈ 𝓝 a) : HoldsSet S x := h hS

theorem Near.tendsto (h : Near x a) : Tendsto id (hyperFilter x) (𝓝 a) :=
  tendsto_id'.mpr h

theorem Near.ns (h : Near x a) : NS x := ⟨a, h⟩

theorem Near.unique [T2Space A] (h : Near x a) {b : A} (k : Near x b) : a = b :=
  tendsto_nhds_unique h.tendsto k.tendsto

theorem Near.mem_of_closed (h : Near x a) {S : Set A} (hc : IsClosed S) (hx : HoldsSet S x) :
    a ∈ S := hc.mem_of_tendsto h.tendsto hx

theorem Near.map (h : Near x a) {f : A → B} (hf : ContinuousAt f a) :
    Near (hmap f x) (f a) := by
  rw [Near, hyperFilter_map]
  exact hf.tendsto.mono_left h

theorem NS.map (h : NS x) {f : A → B} (hf : Continuous f) : NS (hmap f x) :=
  (h.choose_spec.map hf.continuousAt).ns

theorem Near.pair (h : Near x a) (k : Near y b) : Near (hpair x y) (a,b) := by
  rw [Near, nhds_prod_eq]
  intro S hS
  obtain ⟨U,hU,V,hV,le⟩ := mem_prod_iff.mp hS
  rw [mem_hyperFilter]
  have hx := h.mem hU
  have hy := k.mem hV
  standardize with hx hy; exact le ⟨hx,hy⟩

theorem NS.pair (h : NS x) (k : NS y) : NS (hpair x y) :=
  (h.choose_spec.pair k.choose_spec).ns

theorem Near.map' (h : Near x a) (f : A → B) (hf : ContinuousAt f a)
    (e : y = hmap f x) : Near y (f a) := e.symm ▸ h.map hf

theorem NS.map' (h : NS x) (f : A → B) (hf : Continuous f)
    (e : y = hmap f x) : NS y := e.symm ▸ h.map hf

theorem Near.map₂ (h : Near x a) (k : Near y b) {f : A → B → C}
    (hf : ContinuousAt (fun z : A × B => f z.1 z.2) (a,b)) :
    Near (hmap₂ f x y) (f a b) :=
  (h.pair k).map' _ hf (by standardize; rfl)

theorem NS.map₂ (h : NS x) (k : NS y) {f : A → B → C}
    (hf : Continuous (fun z : A × B => f z.1 z.2)) : NS (hmap₂ f x y) :=
  (h.choose_spec.map₂ k.choose_spec hf.continuousAt).ns

theorem near_of_compact {K : Set A} (hK : IsCompact K) (hx : HoldsSet K x) :
    ∃ a ∈ K, Near x a :=
  (isCompact_iff_ultrafilter_le_nhds.mp hK) (hyperUltrafilter x) (le_principal_iff.mpr hx)

theorem ns_of_compact {K : Set A} (hK : IsCompact K) (hx : HoldsSet K x) : NS x :=
  (near_of_compact hK hx).choose_spec.2.ns

theorem ns_of_compactSpace [CompactSpace A] (x : Hy A) : NS x :=
  ns_of_compact isCompact_univ (by standardize; trivial)
end Topology

section Metric
variable [PseudoMetricSpace A] {x : Hy A} {a : A}

theorem grow_iff_std (r : ℝˢ) : r ≼ 1 ↔ ∃ t : ℝ, |r| ≤ std t := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨max 2 |(2 : ℝ)| ^ m, ?_⟩
    simpa [std_pow, std_ofNat] using h
  · rintro ⟨t,h⟩; trop

theorem much_iff_std (r : ℝˢ) : r ≺ 1 ↔ ∀ ε : ℝ, 0 < ε → |r| < std ε := by
  constructor
  · intro h ε hε
    have : 0 < std ε := by standardize; assumption
    trop
  · rintro h ⟨m,hm⟩
    have k := h ((2 ^ m)⁻¹) (by positivity)
    norm_num [std_inv, std_pow, std_ofNat] at k hm
    exact not_lt_of_ge hm ((lt_inv_mul_iff₀ (by positivity)).mp (by simpa using k))

theorem near_iff_hdist : Near x a ↔ hdist x (std a) ≺ 1 := by
  rw [Near, Metric.nhds_basis_ball.ge_iff, much_iff_std]
  refine forall_congr' fun ε => imp_congr_right fun _ => ?_
  rw [mem_hyperFilter]
  standardize; rw [Metric.mem_ball, abs_of_nonneg dist_nonneg]

theorem Near.hdist (h : Near x a) : hdist x (std a) ≺ 1 := near_iff_hdist.mp h

theorem near_real {r : ℝˢ} {z : ℝ} : Near r z ↔ r =ₐ[2] std z := by
  rw [near_iff_hdist, show hdist r (std z) = |r - std z| by standardize; exact Real.dist_eq ..]
  constructor <;> intro h <;> trop

theorem Near.almost {r : ℝˢ} {z : ℝ} (h : Near r z) : r =ₐ[2] std z := near_real.mp h

theorem NS.bounded {r : ℝˢ} (h : NS r) : r ≼ 1 := by
  obtain ⟨z,h⟩ := h
  rw [near_real] at h
  trop

theorem Near.dist {y : Hy A} {b : A} (h : Near x a) (k : Near y b) :
    Near (NSA.hdist x y) (dist a b) :=
  (h.pair k).map' (fun z => Dist.dist z.1 z.2) (by fun_prop) (by standardize; rfl)

theorem NS.hdist {y : Hy A} (h : NS x) (k : NS y) : hdist x y ≼ 1 :=
  (h.choose_spec.dist k.choose_spec).ns.bounded

theorem ns_iff_hdist [ProperSpace A] (a : A) : NS x ↔ hdist x (std a) ≼ 1 := by
  refine ⟨fun h => h.hdist (ns_std a), fun h => ?_⟩
  obtain ⟨R,hR⟩ := (grow_iff_std _).mp h
  apply ns_of_compact (isCompact_closedBall a R)
  standardize with hR
  exact (le_abs_self _).trans hR

theorem ns_real {r : ℝˢ} : NS r ↔ r ≼ 1 := by
  refine ⟨NS.bounded, fun h => (ns_iff_hdist 0).mpr ?_⟩
  rw [show hdist r (std 0) = |r| by standardize; simp [Real.dist_eq]]
  trop

end Metric

section
variable [PseudoMetricSpace A]

@[simp] theorem hdist_self (x : Hy A) : hdist x x = 0 := by standardize; simp

@[simp] theorem hdist_std (x y : A) : hdist (std x) (std y) = std (dist x y) := by
  standardize; rfl

@[trop_trigger hdist] theorem hdist_nonneg (x y : Hy A) : 0 ≤ hdist x y := by
  standardize; exact dist_nonneg

theorem hdist_comm (x y : Hy A) : hdist x y = hdist y x := by standardize; exact dist_comm ..

theorem hdist_triangle (x y z : Hy A) : hdist x z ≤ hdist x y + hdist y z := by
  standardize; exact dist_triangle ..

theorem Near.congr {x y : Hy A} {a : A} (h : Near x a) (k : NSA.hdist x y ≺ 1) :
    Near y a := by
  rw [hdist_comm] at k
  rw [near_iff_hdist] at h ⊢
  have := hdist_triangle y x (std a)
  trop
end

end OAI.NumberTheory.RankCircuits.NSA
