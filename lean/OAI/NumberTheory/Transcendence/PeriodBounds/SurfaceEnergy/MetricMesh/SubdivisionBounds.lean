module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.LipschitzGluing
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric

/-!
# Lipschitz criteria by subdivision

Subdivision is exact: neither Lipschitz constants nor chain distances
change, except for the obvious factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

variable {ι : Type}

section
variable {Y : Type*} [PseudoMetricSpace Y] {L : ℝ≥0}

lemma Panel.lip_iff {f : ℂ → Y} (n) :
    LipschitzOnWith L f patch ↔
    ∀ u : Panel n, LipschitzOnWith (L * (step n).toNNReal) (f ∘ u.map) patch := by
  refine ⟨fun h u => h.comp u.lipschitz.lipschitzOnWith u.mapsTo, fun h => ?_⟩
  refine lipschitzOnWith_of_pieces convex_patch (fun u : Panel n => u.piece)
    (fun u => u.isCompact.isClosed) (fun _ => Panel.cover n) fun u => ?_
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨_,x,hx,rfl⟩ _ ⟨_,y,hy,rfl⟩
  rw [u.dist_map]
  simpa [Real.coe_toNNReal _ (step_pos n).le,mul_assoc] using (h u).dist_le_mul x hx y hy

lemma faceLip_loom {f : ι → ℂ → Y} (n) :
    FaceLip (L * (step n).toNNReal) (loom f n) ↔ FaceLip L f :=
  (Prod.forall.trans (forall_congr' fun i => (Panel.lip_iff (L := L) (f := f i) n).symm))

end

variable {S : Type*} (p : ι → ℂ → S) {r : ℝ}

lemma faceLip_tread (hr : 0 ≤ r) (x : S) (L : ℝ≥0) :
    FaceLip L (fun i => (fun y => L * tread p r x y) ∘ p i) := by
  intro i
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  simp only [Function.comp_apply]
  rw [Real.dist_eq,← mul_sub,abs_mul,
    abs_of_nonneg L.coe_nonneg]
  gcongr
  refine le_trans ?_ (tread_step p r i hz hw)
  rw [abs_le]
  constructor <;> linarith [tread_triangle p hr x (p i z) (p i w),
    tread_triangle p hr x (p i w) (p i z), tread_comm p r (p i z) (p i w)]

/-- Duality with Lipschitz functions (bounded to match the truncation). -/
lemma le_scaled_tread_iff (hr : 0 ≤ r) (L : ℝ≥0) (x y : S) (d : ℝ) :
    d ≤ L * tread p r x y ↔
    ∃ f : S → ℝ, FaceLip L (fun i => f ∘ p i) ∧
      d ≤ f y - f x ∧ f y - f x ≤ L * r := by
  constructor
  · intro h
    refine ⟨_,faceLip_tread p hr x L,?_⟩
    rw [tread_self p hr,mul_zero,sub_zero]
    exact ⟨h,mul_le_mul_of_nonneg_left (tread_le ..) L.coe_nonneg⟩
  rintro ⟨f,hf,h₁,h₂⟩
  apply h₁.trans
  rcases (tread_le p r x y).eq_or_lt with e|lt
  · rwa [e]
  · exact le_trans (by rw [dist_comm (f x), Real.dist_eq]; exact le_abs_self _) (hf.dist_le_tread lt)

lemma tread_loom (n : ℕ) (hr : 0 ≤ r) (x y : S) :
    step n * tread (loom p n) r x y = tread p (step n * r) x y := by
  let L := 1 * (step n).toNNReal
  have e : (L:ℝ) = step n := by simp [L,Real.coe_toNNReal _ (step_pos n).le]
  have lip (f : S → ℝ) : FaceLip L (fun i => f ∘ loom p n i) ↔ FaceLip 1 (fun i => f ∘ p i) :=
    faceLip_loom (f := fun i => f ∘ p i) n
  refine eq_of_forall_le_iff fun d => ?_
  nth_rw 1 [← e]
  rw [le_scaled_tread_iff _ hr]
  simpa only [NNReal.coe_one,one_mul,lip,e] using
    (le_scaled_tread_iff p (mul_nonneg (step_pos n).le hr) 1 x y d).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
