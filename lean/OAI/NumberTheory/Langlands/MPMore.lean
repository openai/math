module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
public import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps

/-! Moment and Jordan property of multi-profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Langlands.TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace MP

variable {ι κ : Type*} (f g : MP G ι)

theorem moment_eq_sum {f : MP G ι} {s : Finset ι} (hf : f.support ⊆ s) :
    f.moment = ∑ i ∈ s, (f i).moment :=
  Finsupp.sum_of_support_subset _ hf _ fun _ _ ↦ Profile.moment_zero

/-- Multi-profile moment as a linear map. -/
def momentLinear : MP G ι →ₗ[ℝ≥0] ℝ :=
  Finsupp.lsum ℝ≥0 (fun _ ↦ {
    toFun := Profile.moment
    map_add' := Profile.moment_add
    map_smul' := fun c p ↦ Profile.moment_smul p c })

theorem momentLinear_apply : momentLinear f = f.moment := rfl

@[simp] theorem moment_zero : (0 : MP G ι).moment = 0 :=
  map_zero (momentLinear (G := G) (ι := ι))

@[simp] theorem moment_single (i : ι) (p : Profile G) :
    (Finsupp.single i p).moment = p.moment := by
  simp [Finsupp.moment]

@[simp] theorem moment_add : (f + g).moment = f.moment + g.moment :=
  map_add momentLinear _ _

@[simp] theorem moment_sum (s : Finset κ) (f : κ → MP G ι) :
    (∑ i ∈ s, f i).moment = ∑ i ∈ s, (f i).moment :=
  map_sum momentLinear _ _

@[simp] theorem moment_smul (c : ℝ≥0) : (c • f).moment = c * f.moment :=
  momentLinear.map_smul c f

@[simp] theorem moment_nsmul (n : ℕ) : (n • f).moment = n • f.moment :=
  map_nsmul momentLinear _ _

@[simp] theorem moment_mapDomain (i : ι → κ) : (f.mapDomain i).moment = f.moment :=
  Finsupp.sum_mapDomain_index (fun _ ↦ Profile.moment_zero) (fun _ ↦ Profile.moment_add)

@[gcongr] theorem moment_le_moment {f g : MP G ι} (h : f ≤ g) : f.moment ≤ g.moment := by
  rw [moment_eq_sum (Finsupp.support_mono h), moment_eq_sum (f := g) (subset_refl _)]
  exact Finset.sum_le_sum fun i _ ↦ Profile.moment_le_moment (h i)

@[simp] theorem moment_nonneg : 0 ≤ f.moment :=
  moment_zero (G := G) (ι := ι) ▸ moment_le_moment (show 0 ≤ f from bot_le)

theorem moment_sub_of_le {f g : MP G ι} (h : g ≤ f) :
    (f - g).moment = f.moment - g.moment := by
  rw [eq_sub_iff_add_eq, ← moment_add, sub_add_eq_sup, sup_eq_left.mpr h]

@[simp] theorem jordan_single (i : ι) (f : Profile G) :
    (Finsupp.single i f).Jordan ↔ f.Jordan := by
  refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
  by_cases he : i = j
  · simpa [he] using h
  · simp [he]

end MP

variable {ι κ : Type*} {f g : MP G ι}

@[simp] theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.zero : (0 : MP G ι).Jordan := fun _ ↦ Profile.Jordan.zero

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.add (hf : f.Jordan) (hg : g.Jordan) : (f + g).Jordan :=
  fun i ↦ (hf i).add (hg i)

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.sup (hf : f.Jordan) (hg : g.Jordan) : (f ⊔ g).Jordan :=
  fun i ↦ (hf i).sup (hg i)

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.inf (hf : f.Jordan) (hg : g.Jordan) : (f ⊓ g).Jordan :=
  fun i ↦ (hf i).inf (hg i)

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.sub (hf : f.Jordan) (hg : g.Jordan) : (f - g).Jordan :=
  fun i ↦ (hf i).sub (hg i)

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.smul (hf : f.Jordan) (c : ℝ≥0) : (c • f).Jordan :=
  fun i ↦ (hf i).smul c

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.sum {s : Finset κ} {q : κ → MP G ι}
    (h : ∀ i ∈ s, (q i).Jordan) : (∑ i ∈ s, q i).Jordan :=
  Finset.sum_induction q Finsupp.Jordan (fun _ _ ↦ Finsupp.Jordan.add) .zero h

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.mapDomain (hf : f.Jordan) (j : ι → κ) : (f.mapDomain j).Jordan := by
  unfold Finsupp.mapDomain Finsupp.sum
  exact Finsupp.Jordan.sum fun i _ ↦ (MP.jordan_single _ _).mpr (hf i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
