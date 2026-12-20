module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open MeasureTheory
open scoped CompactlySupported

section Linear

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A ray of translations preserving the graph. -/
def Extends (S : Set (V × ℝ)) (x : V × ℝ) : Prop :=
  ∀ y ∈ S, ∀ r : ℝ, 0 < r → y + r • x ∈ S

variable {S : Set (V × ℝ)} {x y : V × ℝ}

lemma Extends.zero : Extends S 0 :=
  fun _ hy _ _ => by simpa

lemma Extends.add (hx : Extends S x) (hy : Extends S y) :
    Extends S (x+y) := fun z hz r hr => by
  rw [smul_add, ← add_assoc]
  exact hy _ (hx _ hz r hr) _ hr

lemma Extends.smul (hx : Extends S x) {t : ℝ} (ht : 0 < t) :
    Extends S (t • x) := fun z hz r hr => by
  rw [smul_smul]
  exact hx _ hz _ (mul_pos hr ht)


private def rel (S : Set (V × ℝ)) (x : V × ℝ) : Submodule ℝ (V × ℝ) where
  carrier := {y | ∃ a b, Extends S a ∧ Extends S b ∧ ∃ r : ℝ, y = a - b + r • x}
  zero_mem' := ⟨0,0,.zero,.zero,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,r,rfl⟩ ⟨c,d,hc,hd,t,rfl⟩
    exact ⟨_,_,ha.add hc,hb.add hd,r+t,by rw [add_smul]; abel⟩
  smul_mem' := by
    rintro r _ ⟨a,b,ha,hb,t,rfl⟩
    rcases lt_trichotomy 0 r with h | rfl | h
    · exact ⟨_,_,ha.smul h,hb.smul h,r*t,by rw [smul_add,smul_sub,smul_smul]⟩
    · exact ⟨0,0,.zero,.zero,0,by simp⟩
    · exact ⟨_,_, hb.smul (neg_pos.mpr h),ha.smul (neg_pos.mpr h),r*t,
        by rw [smul_add,smul_sub,smul_smul,neg_smul,neg_smul]; abel⟩

private lemma rotate (h0 : 0 ∈ S) (hx : x ∈ S) (hy : y ∈ rel S x) :
    ∃ c ∈ S, ∃ d ∈ S, ∃ s : ℝ, 0 < s ∧ s • y = d - c := by
  obtain ⟨a,b,ha,hb,r,rfl⟩ := hy

  rcases lt_trichotomy 0 r with h | rfl | h
  · have hp := inv_pos.mpr h
    exact ⟨_,hb _ h0 _ hp,_,ha _ hx _ hp,_,hp, by
      rw [smul_add,smul_sub,smul_smul,inv_mul_cancel₀ h.ne',one_smul]; abel⟩
  · exact ⟨_,hb _ h0 _ zero_lt_one,_,ha _ h0 _ zero_lt_one,_,zero_lt_one,by simp⟩
  · have hp : 0 < -r⁻¹ := neg_pos.mpr (inv_neg''.mpr h)
    exact ⟨_,hb _ hx _ hp,_,ha _ h0 _ hp,_,hp,by
      rw [smul_add,smul_sub,smul_smul,neg_mul,inv_mul_cancel₀ h.ne,neg_smul (1:ℝ),one_smul]
      abel⟩

variable [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

lemma linearize (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hd : ∀ v : V, ∃ y, Extends S y ∧ v ≤ y.1) :
    ∃ g : V →ₗ[ℝ] ℝ, Monotone g ∧ g x.1 = x.2 ∧ ∀ y, Extends S y → g y.1 = y.2 := by
  have pos y (hy : y ∈ rel S x) (h : 0 ≤ y.1) : 0 ≤ y.2 := by
    obtain ⟨a,ha,b,hb,r,hr,e⟩ := rotate h0 hx hy

    have h' : 0 ≤ (r • y).1 := smul_nonneg hr.le h
    rw [e] at h'
    have h'' : 0 ≤ (r • y).2 := by
      rw [e]
      exact sub_nonneg.mpr (hm _ ha _ hb (sub_nonneg.mp h'))
    exact nonneg_of_mul_nonneg_right h'' hr
  let f := (rel S x).toLinearPMap
  have hf : f.graph = rel S x := by
    apply Submodule.toLinearPMap_graph_eq
    intro y hy he
    exact le_antisymm (neg_nonneg.mp (pos _ ((rel S x).neg_mem hy)
      (by simp [he]))) (pos _ hy he.ge)
  have mem y (he : Extends S y) : y ∈ rel S x := ⟨y,0,he,.zero,0,by simp⟩
  obtain ⟨g,hg,hpos⟩ := riesz_extension (PointedCone.positive ℝ V) f
    (fun y hy => pos (y,f y) (by rw [← hf]; exact f.mem_graph y) hy)
    (fun v => by
      obtain ⟨y,he,hle⟩ := hd (-v)
      have := mem _ he
      rw [← hf,f.mem_graph_iff] at this
      obtain ⟨a,ha,-⟩ := this
      exact ⟨a,neg_le_iff_add_nonneg.mp (by rw [ha]; exact hle)⟩)
  have hg' y (hy : y ∈ rel S x) : g y.1 = y.2 := by
    rw [← hf, f.mem_graph_iff] at hy
    obtain ⟨a,ha,he⟩ := hy
    rw [← ha,hg,he]

  refine ⟨g,?_,hg' _ ⟨0,0,.zero,.zero,1,by simp⟩,fun y hy => hg' y (mem y hy)⟩
  intro a b hab
  rw [← sub_nonneg, ← map_sub]
  exact hpos _ (sub_nonneg.mpr hab)

omit [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V] in
lemma Extends.sum {ι : Type*} (s : Finset ι) (e : ι → V × ℝ) (h : ∀ i, Extends S (e i)) :
    Extends S (∑ i ∈ s, e i) :=
  Finset.sum_induction _ _ (@Extends.add _ _ _ S) .zero (fun i _ => h i)

end Linear

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma representing {S : Set ((X →C_c ℝ) × ℝ)} {x} (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hc : ∀ z : X, ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ 0 < y.1 z) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧ (∫ z, x.1 z ∂μ) = x.2 ∧
      ∀ y, Extends S y → (∫ z, y.1 z ∂μ) = y.2 := by
  have : PosSMulMono ℝ (X →C_c ℝ) :=
    ⟨fun _ hs _ _ h z => mul_le_mul_of_nonneg_left (h z) hs⟩
  suffices hd : ∀ v, ∃ y, Extends S y ∧ v ≤ y.1 by
    obtain ⟨g,hg,h1,h2⟩ := linearize h0 hx hm hd
    exact ⟨RealRMK.rieszMeasure ⟨g,hg⟩,inferInstance,
      (RealRMK.integral_rieszMeasure _ _).trans h1,
      fun y hy => (RealRMK.integral_rieszMeasure _ _).trans (h2 y hy)⟩
  intro f
  have cov z : ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ f z < y.1 z := by
    obtain ⟨y,hy,hn,hp⟩ := hc z
    obtain ⟨r,hr,h⟩ : ∃ r : ℝ, 0 < r ∧ f z / y.1 z < r :=
      (exists_gt (max 0 (f z / y.1 z))).imp (fun r => max_lt_iff.mp)
    exact ⟨_,hy.smul hr,smul_nonneg hr.le hn,(div_lt_iff₀ hp).mp h⟩
  choose e he hn hp using cov
  obtain ⟨s,hs⟩ := f.hasCompactSupport.elim_finite_subcover
    (fun z => {w | f w < (e z).1 w}) (fun z => isOpen_lt f.continuous (e z).1.continuous)
    (fun w _ => Set.mem_iUnion.mpr ⟨w,hp w⟩)

  refine ⟨_,.sum s e he,fun z => ?_⟩
  rw [Prod.fst_sum,CompactlySupportedContinuousMap.sum_apply]
  by_cases hz : z ∈ tsupport f
  · obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact le_trans (show f z < (e w).1 z from h).le
      (Finset.single_le_sum (fun i _ => hn i z) hw)
  · rw [image_eq_zero_of_notMem_tsupport hz]
    exact Finset.sum_nonneg (fun i _ => hn i z)
