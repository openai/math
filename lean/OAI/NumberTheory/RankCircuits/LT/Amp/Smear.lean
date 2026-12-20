module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Transform
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {F : X → Y → ℂ}

lemma compact_eval [T2Space Y] (A : Amp X)
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧ ∀ x ∈ s, ∀ y ∉ t, F x y = 0) :
    HasCompactSupport (fun y => A (fun x => F x y)) := by
  obtain ⟨s,hs,h⟩ := A.exists_within
  obtain ⟨t,ht,z⟩ := k s hs
  apply HasCompactSupport.of_support_subset_isCompact ht
  intro y hy
  by_contra e
  exact hy (within_iff_zero.mp h (c.comp (continuous_id.prodMk continuous_const))
    (fun x hx => z x hx y e))

variable [WeaklyLocallyCompactSpace X]
  [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ]

lemma density_smear (A : Amp X) {B : Amp Y} (D : X → Amp Y)
    (e : ∀ f, Continuous f → B f = A (fun x => D x f))
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧ ∀ x ∈ s, ∀ y ∉ t, F x y = 0)
    (d : ∀ x, (D x).Density μ (F x)) :
    B.Density μ (fun y => A (fun x => F x y)) := by
  refine ⟨A.continuous (c.comp continuous_swap),compact_eval A c k,?_⟩
  intro f hf
  rw [e f hf]
  simp_rw [(d _).eval hf]
  rw [A.integral_swap_of_compact]
  · congr 1; funext y
    exact A.eval_right _ (c.comp (continuous_id.prodMk continuous_const))
  · exact c.mul (hf.comp continuous_snd)
  · intro s hs
    obtain ⟨t,ht,z⟩ := k s hs
    exact ⟨t,ht,fun x hx y hy => by rw [z x hx y hy, zero_mul]⟩

end

open scoped Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} {B : Amp G} {φ : G → ℂ}

lemma Density.push_inv [μ.IsInvInvariant] (h : B.Density μ φ) :
    (B.push (·⁻¹)).Density μ (fun x => φ x⁻¹) := by
  rw [← Measure.map_inv_eq_self μ]
  exact h.push_homeo (Homeomorph.inv G)

lemma Density.star [μ.IsInvInvariant] (h : B.Density μ φ) :
    (star B).Density μ (fun x => star (φ x⁻¹)) :=
  h.mirror.push_inv

lemma Density.point_mul [μ.IsMulLeftInvariant] (h : B.Density μ φ) (x : G) :
    (point x * B).Density μ (fun y => φ (x⁻¹ * y)) := by
  rw [point_mul_push, ← map_mul_left_eq_self μ x]
  exact h.push_homeo (Homeomorph.mulLeft x)

lemma Density.mul_point [μ.IsMulRightInvariant] (h : B.Density μ φ) (x : G) :
    (B * point x).Density μ (fun y => φ (y * x⁻¹)) := by
  rw [mul_point_push, ← map_mul_right_eq_self μ x]
  exact h.push_homeo (Homeomorph.mulRight x)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [IsLocallyFiniteMeasure μ]

lemma Density.mul_left [μ.IsMulLeftInvariant] (h : B.Density μ φ) (A : Amp G) :
    (A * B).Density μ (fun y => A (fun x => φ (x⁻¹ * y))) := by
  refine density_smear A (fun x => point x * B) ?_ (h.cont.comp (by fun_prop)) ?_
    (h.point_mul)
  · intro f hf
    rw [mul_apply _ _ hf]
    simp_rw [point_mul_apply _ _ hf]
  intro s hs
  refine ⟨_,hs.mul h.compact,fun x hx y hy => image_eq_zero_of_notMem_tsupport ?_⟩
  exact fun hz => hy (by simpa using Set.mul_mem_mul hx hz)

lemma Density.mul_right [μ.IsMulRightInvariant] (h : B.Density μ φ) (A : Amp G) :
    (B * A).Density μ (fun y => A (fun x => φ (y * x⁻¹))) := by
  refine density_smear A (fun x => B * point x) ?_ (h.cont.comp (by fun_prop)) ?_
    (h.mul_point)
  · intro f hf
    rw [mul_apply _ _ hf, B.swap A (by fun_prop)]
    simp_rw [mul_point_apply _ _ hf]
  intro s hs
  refine ⟨_,h.compact.mul hs,fun x hx y hy => image_eq_zero_of_notMem_tsupport ?_⟩
  exact fun hz => hy (by simpa using Set.mul_mem_mul hz hx)

end OAI.NumberTheory.RankCircuits.LT.Amp
