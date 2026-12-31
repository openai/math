module

public import OAI.NumberTheory.Langlands.Jordan
public import Mathlib.MeasureTheory.Group.Measure
import OAI.NumberTheory.Langlands.MaskBounds
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Rectangles in the offset group

Refining product masks to respect an offset subdivision (up to small mass), and inner
approximation of a shear by disjoint rectangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Plaque.Rectangles

open Set MeasureTheory Topology Filter
open scoped Pointwise

variable {H : Type} [TopologicalSpace H] [MeasurableSpace H] {ν : Measure H}

def box (r : Jordan ν × Jordan ν) : Set (H × H) :=
  (r.1 : Set H) ×ˢ (r.2 : Set H)

lemma boxes_disjoint (A B : Jordan ν) (p : Finpartition A) (q : Finpartition B) :
    (↑(p.parts ×ˢ q.parts) : Set (Jordan ν × Jordan ν)).PairwiseDisjoint box := by
  rintro r hr s hs n
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hr1,hr2⟩ := Finset.mem_product.mp hr
  obtain ⟨hs1,hs2⟩ := Finset.mem_product.mp hs
  apply n
  exact Prod.ext
    (by_contra fun e => disjoint_left.mp (Jordan.disjoint.mp (p.disjoint hr1 hs1 e)) hx.1 hy.1)
    (by_contra fun e => disjoint_left.mp (Jordan.disjoint.mp (q.disjoint hr2 hs2 e)) hx.2 hy.2)

variable [BorelSpace H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]

set_option linter.unusedSectionVars false

section Grid

variable [IsLocallyFiniteMeasure ν]

lemma box_finite (r : Jordan ν × Jordan ν) : ν.prod ν (box r) ≠ ⊤ := by
  rw [box,Measure.prod_prod]
  exact ENNReal.mul_ne_top r.1.finite r.2.finite

lemma area (A B : Jordan ν) : (ν.prod ν).real (box (A,B)) = ν.real A * ν.real B := by
  rw [box,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

lemma union_area (A B : Jordan ν) (p : Finpartition A) (q : Finpartition B)
    (t : Finset (Jordan ν × Jordan ν)) (ht : t ⊆ p.parts ×ˢ q.parts) :
    (ν.prod ν).real (⋃ r ∈ t, box r) = ∑ r ∈ t, ν.real r.1 * ν.real r.2 := by
  have d : (↑t : Set (Jordan ν × Jordan ν)).PairwiseDisjoint box :=
    fun _ hr _ hs => boxes_disjoint A B p q (ht hr) (ht hs)
  rw [measureReal_biUnion_finset d
    (fun _ _ => (Jordan.measurableSet _).prod (Jordan.measurableSet _)) (fun _ _ => box_finite _)]
  exact Finset.sum_congr rfl (fun r _ => area ..)

lemma grid (A B : Jordan ν) {C : Set (H × H)} (hc : IsCompact C)
    (g : Set (H × H) → Prop)
    (hg : ∀ x ∈ C, ∃ V ∈ 𝓝 x, ∀ S, S ⊆ V → g S) :
    ∀ᶠ z in (atBot : Filter (Finpartition A)) ×ˢ (atBot : Filter (Finpartition B)),
      ∀ x ∈ C, ∀ r ∈ z.1.parts ×ˢ z.2.parts, x ∈ box r → g (closure (box r)) := by
  apply eventually_compact _ _ hc
  intro x hx
  obtain ⟨V,hV,h⟩ := hg x hx
  cases x
  rw [nhds_prod_eq] at hV
  obtain ⟨_,ha,_,hb,sub⟩ := mem_prod_iff.mp hV
  obtain ⟨_,hA,ea⟩ := A.cell_small ha
  obtain ⟨_,hB,eb⟩ := B.cell_small hb
  refine ⟨_, prod_mem_nhds hA hB, ?_⟩
  filter_upwards [tendsto_fst.eventually ea, tendsto_snd.eventually eb]
    with z za zb y hy r hr hy'
  obtain ⟨hr1,hr2⟩ := Finset.mem_product.mp hr
  apply h
  rw [box,closure_prod_eq]
  exact (Set.prod_mono (za _ hr1 _ hy.1 hy'.1) (zb _ hr2 _ hy.2 hy'.2)).trans sub

lemma enclose (A : Jordan ν) {K : Set H} (hK : IsCompact K)
    (h : K ⊆ interior (A : Set H)) :
    ∃ A' : Jordan ν, K ⊆ A' ∧ (A' : Set H) ⊆ interior (A : Set H) ∧
      IsCompact (A' : Set H) := by
  obtain ⟨U,_,hk,hu⟩ := Jordan.exists_between ν hK isOpen_interior h
  have c := U.isJordan.compact
  exact ⟨⟨_, ⟨⟨c.isClosed.measurableSet,
    measure_mono_null frontier_closure_subset U.isJordan.null⟩,by rwa [closure_closure]⟩⟩,
    hk.trans subset_closure, hu, c⟩

lemma trim (A B : Jordan ν) (ε : ℝ) (he : 0 < ε) :
    ∃ X Y : Jordan ν, X ≤ A ∧ Y ≤ B ∧ IsCompact (X : Set H) ∧ IsCompact (Y : Set H) ∧
      ν.real A * ν.real B ≤ ν.real X * ν.real Y + ε := by
  let V := interior (A : Set H) ×ˢ interior (B : Set H)
  have hv : IsOpen V := isOpen_interior.prod isOpen_interior
  have e : ν.prod ν V = ν.prod ν (box (A,B)) := by
    unfold V box
    rw [Measure.prod_prod,A.isJordan.interior_mass_eq,B.isJordan.interior_mass_eq,
      Measure.prod_prod]
  obtain ⟨K,hk,c,le⟩ := inner hv.measurableSet (e.trans_ne (box_finite _)) he
  obtain ⟨X,hx,hxa,cx⟩ := enclose A (c.image continuous_fst)
    (image_subset_iff.mpr (fun _ h => (hk h).1))
  obtain ⟨Y,hy,hyb,cy⟩ := enclose B (c.image continuous_snd)
    (image_subset_iff.mpr (fun _ h => (hk h).2))
  have sub : K ⊆ box (X,Y) :=
    fun _ h => ⟨hx (mem_image_of_mem _ h),hy (mem_image_of_mem _ h)⟩
  refine ⟨X,Y,hxa.trans interior_subset,hyb.trans interior_subset,cx,cy,?_⟩
  rw [← area,← area,Measure.real,← e]
  exact le.trans (add_le_add (measureReal_mono sub (box_finite _)) le_rfl)

/-- Inner approximation by disjoint compact mask rectangles. -/
lemma inner_rectangles (A B : Jordan ν) {V : Set (H × H)} (op : IsOpen V)
    (sub : V ⊆ box (A,B)) (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∃ r : Fin N → Jordan ν × Jordan ν,
      (∀ i, (r i).1 ≤ A ∧ (r i).2 ≤ B ∧ IsCompact ((r i).1 : Set H) ∧
        IsCompact ((r i).2 : Set H) ∧ box (r i) ⊆ V) ∧
      Pairwise (fun i j => Disjoint (box (r i)) (box (r j))) ∧
      (ν.prod ν).real V ≤ ∑ i, ν.real (r i).1 * ν.real (r i).2 + ε := by
  classical
  have fin := (lt_of_le_of_lt (measure_mono sub)
    (lt_top_iff_ne_top.mpr (box_finite _))).ne
  obtain ⟨C,hC,c,le⟩ := inner op.measurableSet fin (half_pos he)
  obtain ⟨⟨p,q⟩,h⟩ := (grid A B c (· ⊆ V)
    (fun _ hx => ⟨_,op.mem_nhds (hC hx),fun _ => id⟩)).exists
  let t := (p.parts ×ˢ q.parts).filter (fun r => box r ⊆ V)
  have ht : t ⊆ p.parts ×ˢ q.parts := Finset.filter_subset _ _
  have hu : C ⊆ ⋃ r ∈ t, box r := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := (Jordan.mem_part p (sub (hC hx)).1).exists
    obtain ⟨b,hb,hxb⟩ := (Jordan.mem_part q (sub (hC hx)).2).exists
    have hr : (a,b) ∈ p.parts ×ˢ q.parts := Finset.mem_product.mpr ⟨ha,hb⟩
    exact mem_iUnion₂.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨hr,
      subset_closure.trans (h _ hx _ hr ⟨hxa,hxb⟩)⟩,hxa,hxb⟩
  have sv : (⋃ r ∈ t, box r) ⊆ V :=
    iUnion₂_subset (fun _ hr => (Finset.mem_filter.mp hr).2)
  have le' := measureReal_mono hu
    (lt_of_le_of_lt (measure_mono sv) (lt_top_iff_ne_top.mpr fin)).ne
  let e := (Fintype.equivFin t).symm
  obtain ⟨δ,hδ,hs⟩ := (to_countable (univ : Set (Fin (Fintype.card t)))).exists_pos_forall_sum_le
    (half_pos he)
  choose X Y hx hy cx cy hxy using fun i => trim (e i).val.1 (e i).val.2 _ (hδ i)
  have sm i : box (X i,Y i) ⊆ box (e i).val := Set.prod_mono (hx i) (hy i)
  refine ⟨_,fun i => (X i,Y i), ?_, fun i j n => ?_, ?_⟩
  · intro i
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (ht (e i).property)
    exact ⟨(hx i).trans (p.le ha), (hy i).trans (q.le hb),cx i,cy i,
      (sm i).trans (Finset.mem_filter.mp (e i).property).2⟩
  · exact (boxes_disjoint A B p q (ht (e i).property) (ht (e j).property)
      (Subtype.val_injective.ne (e.injective.ne n))).mono (sm i) (sm j)
  · rw [union_area A B p q t ht, ← Finset.sum_attach, Finset.attach_eq_univ,
      ← e.sum_comp] at le'
    dsimp only
    have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hxy i)
    rw [Finset.sum_add_distrib] at k
    linarith [hs Finset.univ (subset_univ _)]

end Grid

variable [Group H] [IsTopologicalGroup H] [ν.IsHaarMeasure]

/-- For a range of anchor positions and a mask of allowed relative offsets, approximate
the pairs from inside by compact rectangles. The second position lies in the pointwise
product of range with mask. `B` denotes any given mask containing this product. -/
lemma shear_inner (A Ω B : Jordan ν)
    (sub : (A : Set H) * (Ω : Set H) ⊆ B) (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∃ r : Fin N → Jordan ν × Jordan ν,
      (∀ i, (r i).1 ≤ A ∧ (r i).2 ≤ B ∧ IsCompact ((r i).1 : Set H) ∧
        IsCompact ((r i).2 : Set H) ∧
        ((r i).1 : Set H)⁻¹ * ((r i).2 : Set H) ⊆ interior (Ω : Set H)) ∧
      Pairwise (fun i j => Disjoint (box (r i)) (box (r j))) ∧
      ν.real A * ν.real Ω ≤ ∑ i, ν.real (r i).1 * ν.real (r i).2 + ε := by
  let V := interior (A : Set H) ×ˢ interior (Ω : Set H)
  let f (z : H × H) := (z.1,z.1⁻¹*z.2)
  have op : IsOpen V := isOpen_interior.prod isOpen_interior
  have mp : MeasurePreserving f (ν.prod ν) (ν.prod ν) :=
    measurePreserving_prod_inv_mul ν ν
  have hs : f ⁻¹' V ⊆ box (A,B) := fun _ h =>
    ⟨interior_subset h.1, sub ⟨_, interior_subset h.1, _, interior_subset h.2, by simp [f]⟩⟩
  obtain ⟨N,r,hr,d,le⟩ := inner_rectangles A B
    (op.preimage (by unfold f; fun_prop)) hs ε he
  rw [mp.measureReal_preimage op.measurableSet.nullMeasurableSet,Measure.real] at le
  unfold V at le
  rw [Measure.prod_prod, A.isJordan.interior_mass_eq, Ω.isJordan.interior_mass_eq,
    ENNReal.toReal_mul] at le
  refine ⟨N,r,fun i => ?_,d,le⟩
  obtain ⟨ha,hb,ca,cb,h⟩ := hr i
  refine ⟨ha,hb,ca,cb,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  simpa [f] using (h (a := (x⁻¹,y)) ⟨hx,hy⟩).2

/-- Two cells are good if (even on their boundaries) their relative offsets all land
in the interior of the same part. -/
def Good {Ω : Jordan ν} (P : Finpartition Ω) (X Y : Jordan ν) : Prop :=
  ∃ W ∈ P.parts,
    (closure (X : Set H))⁻¹ * closure (Y : Set H) ⊆ interior (W : Set H)

open Classical in
/-- All but small pair area is good after subdivision. -/
lemma eventually_good (A B Ω : Jordan ν)
    (h : (A : Set H)⁻¹ * (B : Set H) ⊆ Ω)
    (P : Finpartition Ω) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ z in (atBot : Filter (Finpartition A)) ×ˢ (atBot : Filter (Finpartition B)),
      ∑ r ∈ (z.1.parts ×ˢ z.2.parts).filter (fun r => ¬Good P r.1 r.2),
        ν.real r.1 * ν.real r.2 ≤ ε := by
  let F := ⋃ w ∈ P.parts, frontier (w : Set H)
  let f (z : H × H) := z.1⁻¹ * z.2
  have cf : Continuous f := by unfold f; fun_prop
  have hF : MeasurableSet F :=
    .biUnion (Finset.countable_toSet _) (fun _ _ => isClosed_frontier.measurableSet)
  have nF : ν F = 0 := by
    have : ν (⋃ w : P.parts, frontier (w.val : Set H)) = 0 :=
      measure_iUnion_null fun w => w.val.isJordan.null
    simpa only [F,iUnion_subtype] using this
  let S := box (A,B) \ f ⁻¹' F
  have m : MeasurableSet S :=
    (A.measurableSet.prod B.measurableSet).diff (hF.preimage cf.measurable)
  have e : ν.prod ν S = ν.prod ν (box (A,B)) :=
    measure_sdiff_null ((quasiMeasurePreserving_inv_mul ν ν).preimage_null nF)
  obtain ⟨C,hC,c,le⟩ := inner m (e.trans_ne (box_finite _)) he
  have sub := hC.trans sdiff_subset
  let g (U : Set (H × H)) := ∃ w ∈ P.parts, U ⊆ f ⁻¹' interior (w : Set H)
  have hg (x) (hx : x ∈ C) : ∃ V ∈ 𝓝 x, ∀ U, U ⊆ V → g U := by
    have : f x ∈ Ω := h ⟨_,show x.1⁻¹ ∈ (A : Set H)⁻¹ by simpa using (sub hx).1,
      _,(sub hx).2,rfl⟩
    obtain ⟨w,hw,fx⟩ := (Jordan.mem_part P this).exists
    have hi : x ∈ f ⁻¹' interior (w : Set H) := by
      by_contra hn
      exact (hC hx).2 (mem_iUnion₂.mpr ⟨w,hw,subset_closure fx,hn⟩)
    exact ⟨_,(isOpen_interior.preimage cf).mem_nhds hi,fun _ u => ⟨w,hw,u⟩⟩
  filter_upwards [grid A B c g hg] with ⟨p,q⟩ gr
  rw [← union_area A B p q _ (Finset.filter_subset _ _)]
  apply le_trans (b := (ν.prod ν).real (box (A,B) \ C))
  · refine measureReal_mono (iUnion₂_subset fun r hr x hx => ?_)
      (lt_of_le_of_lt (measure_mono sdiff_subset)
        (lt_top_iff_ne_top.mpr (box_finite _))).ne
    obtain ⟨pq,bad⟩ := Finset.mem_filter.mp hr
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp pq
    refine ⟨⟨p.le ha hx.1,q.le hb hx.2⟩, fun hc => bad ?_⟩
    obtain ⟨w,hw,fw⟩ := gr x hc r pq hx
    refine ⟨w,hw,?_⟩
    rw [box,closure_prod_eq] at fw
    rintro _ ⟨y,hy,z,hz,rfl⟩
    simpa [f] using fw (a := (y⁻¹,z)) ⟨hy,hz⟩
  · rw [measureReal_sdiff sub c.measurableSet (box_finite _), Measure.real, ← e]
    exact sub_le_iff_le_add'.mpr le

end OAI.NumberTheory.Langlands.Plaque.Rectangles
