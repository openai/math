module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Canon
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Valid

/-!
# Localizing test labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}

namespace Fits

theorem mkSelf (z : Vec I) {p : Label D I} (h : p.i = p.j) : Fits z p := by
  simpa [Fits,zone,h,compl_singleton_eq] using p.test.support

theorem dose {z : Vec I} {p : Label D I} (h : Fits z p) (c) : Fits z (dose c p) :=
  (dose_tsupport c p).trans h

theorem all (z : Vec I) (h : 0 < period D) (p : Label D I) : Fits z p := by
  by_cases d : p.i = p.j
  · exact mkSelf z d
  simp [Fits,zone,d,allowed,h.ne']

end Fits

/-- With same endpoints. -/
structure Plus (p q r : Label D I) : Prop where
  li : p.i = r.i
  lj : p.j = r.j
  ri : q.i = r.i
  rj : q.j = r.j
  add : r.f = p.f + q.f

omit [MeasurableSpace D] [Setup D] in
theorem cut_test [T2Space D] [LocallyCompactSpace D] {p : Label D I} {s t : Set D}
    (hs : IsOpen s) (ht : IsOpen t) (h : tsupport p.f ⊆ s ∪ t) :
    ∃ q r, Plus q r p ∧ tsupport q.f ⊆ s ∧ tsupport r.f ⊆ t := by
  obtain ⟨f,hf,-,one⟩ := NTest.cutoff hs (p.test.compact.diff ht)
    (fun x hx => (h hx.1).resolve_right hx.2)
  let a := fun x => min (2*f x) 1
  let b := fun x => 1 - a x
  have c : Continuous a := (continuous_const.mul hf.continuous).min continuous_const
  have na (x) : 0 ≤ a x := le_min (mul_nonneg (by norm_num) (hf.nonneg _)) zero_le_one
  have nb (x) : 0 ≤ b x := sub_nonneg.mpr (min_le_right ..)
  refine ⟨⟨_,_,_,p.test.mul_left c na⟩,
    ⟨_,_,_,p.test.mul_left (continuous_const.sub c) nb⟩,⟨rfl,rfl,rfl,rfl,?_⟩,?_,?_⟩
  · ext; rw [Pi.add_apply]; dsimp; ring
  · refine tsupport_mul_subset_left.trans (Subset.trans ?_ hf.support)
    exact tsupport_comp_subset (g := fun t : ℝ => min (2*t) 1) (by simp) f
  · have v : tsupport b ⊆ {x | 2*f x ≤ 1} := by
      apply closure_minimal _ (isClosed_le (continuous_const.mul hf.continuous) continuous_const)
      intro x hx
      by_contra! w
      exact hx (sub_eq_zero.mpr (min_eq_right (le_of_not_ge w)).symm)
    intro x hx
    by_contra n
    have m := v (tsupport_mul_subset_left hx)
    rw [mem_ofPred,one _ ⟨tsupport_mul_subset_right hx,n⟩] at m
    norm_num at m

/-- A local-to-global principle for labels on one edge, e.g. for
splitting along the two sides of the tie or into time slices. -/
theorem cut_induction (p : Label D I) (P : Label D I → Prop)
    (empty : ∀ q : Label D I, q.i = p.i → q.j = p.j → tsupport q.f ⊆ ∅ → P q)
    (add : ∀ q r s : Label D I, s.i = p.i → s.j = p.j → Plus q r s → P q → P r → P s)
    (step : ∀ x ∈ tsupport p.f, ∃ U ∈ 𝓝 x,
      ∀ q : Label D I, q.i = p.i → q.j = p.j → tsupport q.f ⊆ U → P q) :
    P p := by
  suffices ∃ s, IsOpen s ∧ tsupport p.f ⊆ s ∧
      ∀ q : Label D I, q.i = p.i → q.j = p.j → tsupport q.f ⊆ s → P q by
    obtain ⟨_, -, h, k⟩ := this
    exact k p rfl rfl h
  refine p.test.compact.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅,isOpen_empty,Subset.rfl,empty⟩
  · rintro _ _ h ⟨s,o,k,w⟩
    exact ⟨s,o,h.trans k,w⟩
  · rintro _ _ ⟨s,o,h,v⟩ ⟨t,u,k,w⟩
    refine ⟨s ∪ t, o.union u, union_subset_union h k, fun l i j m => ?_⟩
    obtain ⟨_,_,a,b,c⟩ := cut_test o u m
    exact add _ _ _ i j a (v _ (a.li.trans i) (a.lj.trans j) b)
      (w _ (a.ri.trans i) (a.rj.trans j) c)
  · intro x hx
    obtain ⟨U,n,v⟩ := step x hx
    exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr n),
      _,isOpen_interior,Subset.rfl,fun q i j h => v q i j (h.trans interior_subset)⟩

theorem compact_slice (t) : IsCompact (slice t : Set D) :=
  isProperMap_time.isCompact_preimage isCompact_singleton

namespace Family

variable (F : Family D)
include F

theorem slice_open (h : 0 < period D) (t) : IsOpen (slice t : Set D) := by
  let a : D → AddSubgroup.zmultiples (period D) := fun x =>
    ⟨time x, (F.discrete h).subset (mem_range_self x)⟩
  exact (isOpen_discrete {r : AddSubgroup.zmultiples (period D) | r.val = t}).preimage
    (show Continuous a from continuous_time.subtype_mk _)

theorem slice_volume (h : 0 < period D) {t} (ht : t ∈ range (time : D → ℝ)) :
    vol (slice t : Set D) = ENNReal.ofReal (period D) := by
  obtain ⟨x,rfl⟩ := ht
  rw [← measure_preimage_mul _ x, ← F.unit h]
  congr 1
  ext
  simp [slice,time_mul]

end Family

theorem rev_supp (p : Label D I) {x} (h : x ∈ tsupport p.rev.f) : x⁻¹ ∈ tsupport p.f :=
  tsupport_comp_subset_preimage p.f continuous_inv
    (tsupport_mul_subset_right (g := p.f ∘ Inv.inv) h)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
