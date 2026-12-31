module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Poincaré series: elementary periodization

Sum over left translates indexed by any type, in particular coset representatives.
We use this for globalization (Paper 6, pu:globalization), and an elementary
local model of limit multiplicity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Filter Set
open scoped Pointwise Topology

variable {G ι : Type*} [Group G]

/-- Periodize a seed by the given left translates. -/
def period (r : ι → G) (f : G → ℂ) : G → ℂ := fun x ↦ ∑' i, f (r i * x)

/-- On each compact set, only finitely many summands can contribute. -/
def LocFinite [TopologicalSpace G] (r : ι → G) (f : G → ℂ) : Prop :=
  ∀ K : Set G, IsCompact K → {i | ∃ x ∈ K, f (r i * x) ≠ 0}.Finite

variable {r : ι → G} {f g : G → ℂ}

lemma period_right {a : G} {c : ℂ} (h : ∀ x, f (x * a) = c * g x) (r : ι → G) (x : G) :
    period r f (x * a) = c * period r g x := by
  simp only [period, ← mul_assoc, h, tsum_mul_left]

lemma period_smul (r : ι → G) (c : ℂ) (f : G → ℂ) : period r (c • f) = c • period r f := by
  funext x
  exact tsum_mul_left

lemma period_left [Group ι] (j : ι →* G) (f : G → ℂ) (a : ι) (x : G) :
    period j f (j a * x) = period j f x := by
  simp_rw [period, ← mul_assoc, ← map_mul]
  exact (Equiv.mulRight a).tsum_eq (fun i ↦ f (j i * x))

/-- Automorphy, allowing periodization modulo cosets. If summands indexed by Γ depend only
on its image under a quotient map, we may periodize using a set-theoretic section. -/
lemma period_left_mod {Γ : Type*} [Group Γ] [Group ι]
    (j : Γ →* G) (p : Γ →* ι) (s : ι → Γ) (hs : ∀ i, p (s i) = i)
    (h : ∀ a b, p a = p b → ∀ x, f (j a * x) = f (j b * x)) (a : Γ) (x : G) :
    period (j ∘ s) f (j a * x) = period (j ∘ s) f x := by
  simp only [period, Function.comp_apply, ← mul_assoc, ← map_mul]
  rw [← (Equiv.mulRight (p a)).tsum_eq (fun i ↦ f (j (s i) * x))]
  exact tsum_congr fun i ↦ h _ _ (by rw [map_mul, hs, hs]; rfl) x

variable [TopologicalSpace G]

lemma LocFinite.summable (hf : LocFinite r f) (x : G) : Summable (fun i ↦ f (r i * x)) :=
  summable_of_hasFiniteSupport <|
    (hf {x} isCompact_singleton).subset fun _ h ↦ ⟨x, rfl, h⟩

lemma period_add (hf : LocFinite r f) (hg : LocFinite r g) :
    period r (f + g) = period r f + period r g := by
  funext x
  exact (hf.summable x).tsum_add (hg.summable x)

lemma period_continuous [ContinuousMul G] [WeaklyLocallyCompactSpace G]
    (hf : Continuous f) (hl : LocFinite r f) : Continuous (period r f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  let I := (hl K hK).toFinset
  have hc : Continuous (fun y ↦ ∑ i ∈ I, f (r i * y)) :=
    continuous_finsetSum _ fun i _ ↦ hf.comp (continuous_const.mul continuous_id')
  refine hc.continuousAt.congr_of_eventuallyEq (mem_of_superset hx fun y hy ↦ ?_)
  exact tsum_eq_sum fun i hi ↦ by
    by_contra h
    exact hi ((hl K hK).mem_toFinset.mpr ⟨y, hy, h⟩)

/-- Support contained in a compact set up to multiplying on the left by some `z t`. -/
def CompactMod {Z : Type*} (z : Z → G) (f : G → ℂ) : Prop :=
  ∃ K : Set G, IsCompact K ∧ ∀ x, f x ≠ 0 → ∃ t, z t * x ∈ K

variable {Z : Type*} {z : Z → G}

/-- Local finiteness by discreteness modulo center. -/
lemma locFinite_of_compactMod [IsTopologicalGroup G] (hf : CompactMod z f)
    (h : ∀ K : Set G, IsCompact K → {i | ∃ t, z t * r i ∈ K}.Finite) :
    LocFinite r f := by
  obtain ⟨S, hS, hs⟩ := hf
  intro K hK
  refine (h (S * K⁻¹) (hS.mul hK.inv)).subset ?_
  rintro i ⟨x, hx, hi⟩
  obtain ⟨t, ht⟩ := hs _ hi
  refine ⟨t, ?_⟩
  rw [← mul_assoc] at ht
  rw [← mul_inv_cancel_right (z t * r i) x]
  exact mul_mem_mul ht (inv_mem_inv.mpr hx)

/-- Boundedness, given automorphy and central transformation law in norm. -/
lemma period_bdd (hc : Continuous (period r f)) (hf : CompactMod z f)
    (ha : ∀ i x, period r f (r i * x) = period r f x)
    (hz : ∀ t x, ‖period r f (z t * x)‖ = ‖period r f x‖) :
    ∃ C, ∀ x, ‖period r f x‖ ≤ C := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.norm.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : ∃ i, f (r i * x) ≠ 0
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨t, ht⟩ := h _ hi
    rw [← ha i, ← hz t]
    exact le_max_of_le_left (hC ⟨_, ht, rfl⟩)
  · push Not at hx
    simp only [period, hx, tsum_zero, norm_zero]
    exact le_max_right ..

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
