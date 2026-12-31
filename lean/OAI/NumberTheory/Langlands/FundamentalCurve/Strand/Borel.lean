module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.OrbitLaw

/-!
Eta's completion really is orbitwise measurability.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  [Grid L] [SecondCountableTopology L.K]

open Tower.Level

private lemma finiteInner (x : L.Pt) :
    ∃ ν : Measure L.Pt, IsFiniteMeasure ν ∧ ν.InnerRegular ∧ orbitLaw x ≪ ν ∧ ν ≪ orbitLaw x := by
  by_cases h : Away x
  · rw [h.orbitLaw_eq]
    obtain ⟨ν,f,a,b⟩ := exists_isFiniteMeasure_absolutelyContinuous (TimeGroup.kappa L.K)
    have c : Continuous (fun z : L.Z => z • x) := by fun_prop
    exact ⟨ν.map _, inferInstance,.map_of_continuous c,a.map c.measurable,b.map c.measurable⟩
  · let p : L.CompactPt := ⟨x,not_not.mp h⟩
    have c := (CompactPt.isOpenEmbedding_pt (L := L)).continuous
    refine ⟨orbitLaw x, ?_, ?_, .refl _, .refl _⟩
    · rw [show x = p.pt from rfl, compact_orbitLaw]
      infer_instance
    · rw [show x = p.pt from rfl, compact_orbitLaw]
      exact .map_of_continuous c

private lemma patch (x : L.Pt) {s : Set L.Pt} (h : NullMeasurableSet s (orbitLaw x)) :
    ∃ p : ℕ → Set L.Pt, (∀ n, IsClosed (p n)) ∧ (∀ n, p n ⊆ s) ∧
      (⋃ n, p n) =ᵐ[orbitLaw x] s := by
  obtain ⟨ν,f,i,a,b⟩ := finiteInner x
  obtain ⟨t,ts,mt,e⟩ := (h.mono_ac b).exists_measurable_subset_ae_eq
  obtain ⟨u,-,hu,l⟩ := exists_seq_strictAnti_tendsto' (by simp : (0:ℝ≥0∞) < 1)
  choose p pt k e' using fun n => mt.exists_isCompact_sdiff_lt (measure_ne_top ν t) (hu n).1.ne'
  have n : ν (t \ ⋃ m, p m) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto' l fun n => le_trans (measure_mono ?_) (e' n).le
    exact sdiff_subset_sdiff_right (subset_iUnion _ n)
  have e₁ : (⋃ m, p m) =ᵐ[ν] t :=
    Filter.EventuallyLE.antisymm (Filter.Eventually.of_forall fun _ hx => iUnion_subset pt hx)
      (ae_le_set.mpr n)
  exact ⟨p, fun n => (k n).isClosed, fun n => (pt n).trans ts, (e₁.trans e).filter_mono a.ae_le⟩

private lemma inside {s : Set L.Pt} (h : ∀ x, NullMeasurableSet s (orbitLaw x)) :
    ∃ p ⊆ s, MeasurableSet p ∧ ∀ i, p =ᵐ[orbitLaw (start i)] s := by
  choose q cl sub e using fun i => patch (start i) (h _)
  let p (n) := {x | x ∈ q (car x) n}
  have mp n : IsClosed (p n) := by
    constructor
    refine isOpen_iff_mem_nhds.mpr fun x hx => Filter.mem_of_superset
      (Filter.inter_mem ((cl (car x) n).isOpen_compl.mem_nhds hx)
        ((open_track x).mem_nhds (MulAction.mem_orbit_self _))) ?_
    intro y hy
    change y ∉ q (car y) n
    rw [show car y = car x from Subtype.ext
          (track_eq ⟨y,MulAction.mem_orbit_self _,hy.2⟩)]
    exact hy.1
  refine ⟨⋃ n, p n, iUnion_subset fun n x hx => sub (car x) n hx,
    .iUnion (fun n => (mp n).measurableSet), fun i => ?_⟩
  refine Filter.EventuallyEq.trans ?_ (e i)
  filter_upwards [orbitLaw_ae (start i)] with x hx
  have k : car x = i := Subtype.ext
    ((track_eq ⟨x,MulAction.mem_orbit_self _,hx⟩).trans (track_start i))
  change (x ∈ ⋃ n, p n) = (x ∈ ⋃ n, q i n)
  simp only [mem_iUnion, p, mem_ofPred_eq, k]

public theorem orbitwise {s : Set L.Pt} :
    NullMeasurableSet s (eta L) ↔ ∀ x, NullMeasurableSet s (orbitLaw x) := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · rw [← eta_on_track]
    exact h.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  obtain ⟨p,ps,mp,e⟩ := inside h
  obtain ⟨q,qs,mq,d⟩ := inside fun x => (h x).compl
  have m : eta L (qᶜ \ p) = 0 := by
    rw [eta_apply (mq.compl.diff mp), ENNReal.tsum_eq_zero]
    intro i
    apply ae_le_set.mp
    filter_upwards [e i,d i] with x ep eq
    rw [ep]
    change x ∉ q → _
    rw [eq]
    exact not_not.mp
  refine mp.nullMeasurableSet.congr (Filter.EventuallyLE.antisymm
    (Filter.Eventually.of_forall fun _ hx => ps hx) (ae_le_set.mpr ?_))
  exact measure_mono_null (sdiff_subset_sdiff (fun _ x y => qs y x) (Subset.refl _)) m

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
