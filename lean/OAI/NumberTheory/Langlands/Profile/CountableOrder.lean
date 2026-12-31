module

public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.Optimization.Langlands.SubmodularMinimization

/-!
# Lattice properties of profiles

In particular, countable nonempty suprema (of bounded profiles) and infima, monotone
completeness of order intervals, submodularity of the distance function.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Profile

open Optimization.Langlands
open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped ENNReal NNReal Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

section

/-- The profile defined by a bounded measurable function. -/
def ofBound (f : TimeGroup G → ℝ) (hm : Measurable f) (hn : 0 ≤ f)
    (h : ∃ b : Profile G, f ≤ b.toFun) : Profile G :=
  ⟨f, by
    obtain ⟨b, hb⟩ := h
    apply b.isSignal.of_norm_le_norm hm
    intro x
    simpa only [norm_apply, Real.norm_of_nonneg (hn x)] using hb x, hn⟩

variable {ι : Type*} [Nonempty ι] [Countable ι]

omit [Countable ι] [Nonempty ι] in
theorem bddAbove_apply {f : ι → Profile G} (hf : BddAbove (range f)) (x : TimeGroup G) :
    BddAbove (range fun i ↦ f i x) := by
  obtain ⟨b, hb⟩ := hf
  exact ⟨b x, forall_mem_range.mpr fun i ↦ hb (mem_range_self i) x⟩

omit [Countable ι] [Nonempty ι] in
theorem bddBelow_apply (f : ι → Profile G) (x : TimeGroup G) :
    BddBelow (range fun i ↦ f i x) :=
  ⟨0, forall_mem_range.mpr fun i ↦ (f i).nonneg_apply x⟩

/-- Countable nonempty supremum for bounded sequences. -/
def countSup (f : ι → Profile G) (hf : BddAbove (range f)) : Profile G :=
  ofBound (fun x ↦ ⨆ i, f i x)
    (.iSup (fun i ↦ (f i).measurable))
    (fun x ↦ by
      let i := Classical.ofNonempty (α := ι)
      exact (f i).nonneg_apply x |>.trans (le_ciSup (bddAbove_apply hf x) i))
    (by
      obtain ⟨b, hb⟩ := hf
      exact ⟨b, fun x ↦ ciSup_le fun i ↦ hb (mem_range_self i) x⟩)

/-- Countable nonempty infimum. -/
def countInf (f : ι → Profile G) : Profile G :=
  ofBound (fun x ↦ ⨅ i, f i x)
    (.iInf (fun i ↦ (f i).measurable))
    (fun x ↦ le_ciInf fun i ↦ (f i).nonneg_apply x)
    (by
      let i := Classical.ofNonempty (α := ι)
      exact ⟨f i, fun x ↦ ciInf_le (bddBelow_apply f x) i⟩)

variable (f : ι → Profile G) (hf : BddAbove (range f)) (x : TimeGroup G)

theorem countSup_apply : countSup f hf x = ⨆ i, f i x := rfl

theorem countInf_apply : countInf f x = ⨅ i, f i x := rfl

theorem le_countSup (i : ι) : f i ≤ countSup f hf :=
  fun x ↦ le_ciSup (bddAbove_apply hf x) i

theorem countInf_le (i : ι) : countInf f ≤ f i :=
  fun x ↦ ciInf_le (bddBelow_apply f x) i

variable {f hf}

theorem countSup_le {g : Profile G} (h : ∀ i, f i ≤ g) : countSup f hf ≤ g :=
  fun x ↦ ciSup_le fun i ↦ h i x

theorem le_countInf {g : Profile G} (h : ∀ i, g ≤ f i) : g ≤ countInf f :=
  fun x ↦ le_ciInf fun i ↦ h i x

theorem isLUB_countSup : IsLUB (range f) (countSup f hf) :=
  ⟨forall_mem_range.mpr (le_countSup f hf), fun _ h ↦ countSup_le (forall_mem_range.mp h)⟩

theorem isGLB_countInf : IsGLB (range f) (countInf f) :=
  ⟨forall_mem_range.mpr (countInf_le f), fun _ h ↦ le_countInf (forall_mem_range.mp h)⟩

end

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem tendsto_countSup {f : ℕ → Profile G} (hm : Monotone f) (hf : BddAbove (range f)) :
    Tendsto f atTop (𝓝 (countSup f hf)) :=
  tendsto_of_dominated (countSup f hf)
    (.of_forall fun x ↦ tendsto_atTop_ciSup (fun _ _ h ↦ hm h x) (bddAbove_apply hf x))
    (.of_forall (le_countSup f hf))

theorem tendsto_countInf {f : ℕ → Profile G} (hm : Antitone f) :
    Tendsto f atTop (𝓝 (countInf f)) :=
  tendsto_of_dominated (f 0)
    (.of_forall fun x ↦ tendsto_atTop_ciInf (fun _ _ h ↦ hm h x) (bddBelow_apply f x))
    (.of_forall fun _ ↦ hm (Nat.zero_le _))

theorem isMonotoneComplete {s : Set (Profile G)} (hb : BddAbove s)
    (hu : ∀ {x y}, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (hd : ∀ {x y}, x ∈ s → y ∈ s → x ⊓ y ∈ s)
    (hc : ∀ (f : ℕ → Profile G) (g : Profile G), (∀ n, f n ∈ s) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → g ∈ s) :
    IsMonotoneComplete s := by
  refine ⟨hu, hd, ?_, ?_⟩
  · intro f hm hf
    have hfb := hb.mono (range_subset_iff.mpr hf)
    exact ⟨countSup f hfb, hc f _ hf (fun x ↦ tendsto_atTop_ciSup
      (fun _ _ h ↦ hm h x) (bddAbove_apply hfb x)), tendsto_countSup hm hfb, isLUB_countSup⟩
  · intro f hm hf
    exact ⟨countInf f, hc f _ hf (fun x ↦ tendsto_atTop_ciInf
      (fun _ _ h ↦ hm h x) (bddBelow_apply f x)), tendsto_countInf hm, isGLB_countInf⟩

theorem isMonotoneComplete_Icc (a b : Profile G) : IsMonotoneComplete (Icc a b) :=
  isMonotoneComplete bddAbove_Icc
    (fun hx hy ↦ ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩)
    (fun hx hy ↦ ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩)
    fun _ _ hf ht ↦
      ⟨fun x ↦ ge_of_tendsto (ht x) (.of_forall fun n ↦ (hf n).1 x),
        fun x ↦ le_of_tendsto (ht x) (.of_forall fun n ↦ (hf n).2 x)⟩

variable (f g h k : Profile G)

/-- The L¹ pseudodistance is a submodular function of the pair. -/
theorem dist_submod :
    dist (f ⊔ h) (g ⊔ k) + dist (f ⊓ h) (g ⊓ k) ≤ dist f g + dist h k := by
  simp only [dist_eq_mass_sup_sub_inf, sub_add_sub_comm]
  rw [sup_sup_sup_comm f h, inf_inf_inf_comm f h]
  apply sub_le_sub
  · rw [← mass_sup_add_mass_inf (f ⊔ g)]
    refine add_le_add le_rfl (mass_le_mass ?_)
    exact le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  · rw [← mass_sup_add_mass_inf (f ⊓ g)]
    refine add_le_add (mass_le_mass ?_) le_rfl
    exact sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
theorem dist_sup_add_inf :
    dist (f ⊔ h) g + dist (f ⊓ h) g = dist f g + dist h g := by
  simp only [dist_eq_mass_sup_sub_inf, sub_add_sub_comm]
  rw [inf_sup_right, sup_inf_right,
    show f ⊔ h ⊔ g = (f ⊔ g) ⊔ (h ⊔ g) by rw [sup_sup_sup_comm f g, sup_idem],
    show f ⊓ h ⊓ g = (f ⊓ g) ⊓ (h ⊓ g) by rw [inf_inf_inf_comm f g, inf_idem],
    mass_sup_add_mass_inf, mass_sup_add_mass_inf]

theorem dist_sup_le_add : dist (f ⊔ g) h ≤ dist f h + dist g h := by
  rw [← dist_sup_add_inf]
  exact le_add_of_nonneg_right dist_nonneg

theorem mass_le_dist_add : f.mass ≤ dist f g + g.mass := by
  simpa using dist_triangle f g 0

theorem ae_le_countInf {ι : Type*} [Nonempty ι] [Countable ι] {u : ι → Profile G}
    {f : Profile G} (h : ∀ i, f.toFun ≤ᵐ[kappa G] (u i).toFun) :
    f.toFun ≤ᵐ[kappa G] (countInf u).toFun :=
  (ae_all_iff.mpr h).mono fun _ hx ↦ le_ciInf hx

theorem countSup_le_ae {ι : Type*} [Nonempty ι] [Countable ι] {u : ι → Profile G}
    {hu : BddAbove (range u)} {f : Profile G} (h : ∀ i, (u i).toFun ≤ᵐ[kappa G] f.toFun) :
    (countSup u hu).toFun ≤ᵐ[kappa G] f.toFun :=
  (ae_all_iff.mpr h).mono fun _ hx ↦ ciSup_le hx

theorem mass_le_mass_ae {f g : Profile G} (h : f.toFun ≤ᵐ[kappa G] g.toFun) :
    f.mass ≤ g.mass :=
  integral_mono_ae f.integrable g.integrable h

theorem dist_of_le_ae {f g : Profile G} (h : f.toFun ≤ᵐ[kappa G] g.toFun) :
    dist f g = g.mass - f.mass := by
  rw [dist_eq, mass, mass, ← integral_sub g.integrable f.integrable]
  exact integral_congr_ae (h.mono fun x hx ↦ by
    simp only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub])

end OAI.NumberTheory.Langlands.Profile
