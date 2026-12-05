module

public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Sobolev.EvalDefs
import OAI.Yamabe.Sobolev.LocalModes
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Sobolev.Modes
import OAI.Yamabe.Sobolev.Eval
import OAI.Yamabe.Sobolev.Atlas.Partition
import OAI.Yamabe.Sobolev.HilbertRanges
import OAI.Yamabe.Manifolds.Space.Basic
import Mathlib.Topology.PartitionOfUnity
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.ChartCalculus

/-! A partition of unity and local frames over torus charts express Sobolev sections as sums of localized Fourier expansions. -/

namespace OAI

/-!
A finite generator of a high Sobolev space.
Choose a finite atlas of coordinates valued in tori, and frames.
The generator of sections pulls back tuples in Modes, multiplies by
a partition of unity and sums. For varying exponents it is given by
the same formula; upon pullback by embeddings in equal dimension
it restricts to the generator for the pulled back atlas.
-/

public noncomputable section
namespace Yamabe.Sobolev.Atlas

open Manifolds Sobolev Filter Set
open scoped Topology

structure CoordinateCover (X E ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  chart : κ → X → UnitAddTorus ι
  frame : κ → X → (E ≃L[ℝ] E)
  cutoff : κ → X → ℝ
  supportBound : κ → Set X

sobModels X D

variable {E ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ] [CompactSpace X]

namespace CoordinateCover

structure CompatiblePartition (A : CoordinateCover X E ι κ) (V : VectorBundle X E) : Prop where
  dim : Fintype.card ι ≤ 4
  closed : ∀ i, IsClosed (A.supportBound i)
  coord : ∀ i x, x ∈ A.supportBound i → SmoothAt ⊤ (A.chart i) x ∧ Function.Bijective (Manifolds.diff (A.chart i) x)
  inj : ∀ i, InjOn (A.chart i) (A.supportBound i)
  frame : ∀ i x, x ∈ A.supportBound i → V.SmoothFrameAt ⊤ (A.frame i) x
  smooth : ∀ i, Smooth ⊤ (A.cutoff i)
  vanish : ∀ i x, x ∉ A.supportBound i → A.cutoff i x = 0
  one : ∀ x, ∑ i, A.cutoff i x = 1

@[expose] def sectionGenerator (A : CoordinateCover X E ι κ) (m : ℕ)
    (u : κ → Modes ι E (m:ℝ)) (x : X) : E :=
  ∑ i, A.cutoff i x • A.frame i x ((u i).eval (A.chart i x))

@[expose] def pull (A : CoordinateCover X E ι κ) {Y : Type} (f : Y → X) :
    CoordinateCover Y E ι κ where
  chart i := A.chart i ∘ f
  frame i := A.frame i ∘ f
  cutoff i := A.cutoff i ∘ f
  supportBound i := f ⁻¹' A.supportBound i

variable {A : CoordinateCover X E ι κ} {V : VectorBundle X E}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [FiniteDimensional
    ℝ E] [CompactSpace X] in
lemma eventually_frame (hV : V.Regular ⊤) (x : X) :
    ∀ᶠ y in 𝓝 x, V.SmoothFrameAt ⊤ (V.frame x) y := by
  simpa only [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] using! ((hV x).2.mono fun y h => h.2)

section
sobModels Y D'

omit [FiniteDimensional ℝ D] [DimensionLEFour D] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional
    ℝ D'] [DimensionLEFour D'] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [Unparameterized Y] in
lemma CompatiblePartition.pull (ha : A.CompatiblePartition V) {f : Y → X}
    (hf : Smooth ⊤ f) (hd : ∀ y, Function.Bijective (Manifolds.diff f y))
    (hi : Function.Injective f) :
    (A.pull f).CompatiblePartition (V.pull f) where
  dim := ha.dim
  closed i := (ha.closed i).preimage hf.continuous
  coord i y hy := by
    obtain ⟨hc, hc'⟩ := ha.coord i _ hy
    refine ⟨hc.comp (hf y), ?_⟩
    change Function.Bijective (Manifolds.diff (A.chart i ∘ f) y)
    rw [diff_comp (hc.of_le le_top) ((hf y).of_le le_top)]
    exact hc'.comp (hd y)
  inj i _ hx _ hy h := hi (ha.inj i hx hy h)
  frame i y hy := SmoothAt.comp (ha.frame i _ hy) (hf y)
  smooth i := (ha.smooth i).comp hf
  vanish i y hy := ha.vanish i _ hy
  one y := ha.one (f y)
end

omit [FiniteDimensional ℝ E] in
theorem exists_good (hV : V.Regular ⊤) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (A : CoordinateCover X E ι κ), A.CompatiblePartition V := by
  classical
  let unit := Fin (Module.finrank ℝ D)
  have d : Fintype.card unit = Module.finrank ℝ D := Fintype.card_fin _
  choose c hc hd using fun x : X => exists_torus_coord x d
  choose s hs hi hc using fun x => eventually_torus_coord (hc x) (hd x)
  let U x := s x ∩ {y | V.SmoothFrameAt ⊤ (V.frame x) y}
  have hu (x) : U x ∈ 𝓝 x := inter_mem (hs x) (eventually_frame hV x)
  obtain ⟨k, hk⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (U x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  obtain ⟨p, hp, hpU⟩ := partitionOfUnity ⊤ (fun i : k => U i) (by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hk (mem_univ x))
    obtain ⟨hik, hi⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,hik⟩, mem_interior_iff_mem_nhds.mp hi⟩)
  exact ⟨unit, k, inferInstance, inferInstance, {
    chart := fun i => c i
    frame := fun i => V.frame i
    cutoff := fun i => p i
    supportBound := fun i => tsupport (p i)
  }, {
    dim := d.trans_le (dimension_le_four D)
    closed := fun _ => isClosed_tsupport _
    coord := fun i x hx => hc i x (hpU i hx).1
    inj := fun i => (hi i).mono (fun _ hx => (hpU i hx).1)
    frame := fun i x hx => (hpU i hx).2
    smooth := hp
    vanish := fun i x hx => image_eq_zero_of_notMem_tsupport hx
    one := fun x => by
      simpa only [finsum_eq_sum_of_fintype] using! p.sum_eq_one (mem_univ x)
  }⟩

variable {m : ℕ} [HighOrder m]
  {P : Type} [TopologicalSpace P] [Space P]
  {n : ℕ∞} {s : Set P} {p : P}

include D in
omit [FiniteDimensional ℝ E] [Fintype κ] [CompactSpace X] in
private theorem sum_mixedRegularity (x : X) {f : κ → P → X → E} {I : Finset κ}
    (h : ∀ i, V.MixedSectionWithin n m (f i) s p x) :
    V.MixedSectionWithin n m (fun q y => ∑ i ∈ I, f i q y) s p x := by
  classical
  induction I using Finset.induction_on
  · simp only [Finset.sum_empty]
    exact Bundle.MixedSectionWithin.zero
  · rename_i i I hi ih
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

omit [FiniteDimensional ℝ E] [CompactSpace X] in
lemma CompatiblePartition.frame_iff (ha : A.CompatiblePartition V) (i x)
    (h : x ∈ A.supportBound i) {F : P → X → E} :
    V.MixedSectionWithin n m F s p x ↔ MixedRegularityWithin n m (fun q y => (A.frame i y).symm (F q y)) s p x :=
  Bundle.MixedSectionWithin.frame (SmoothWithin.of_le (ha.frame i x h) le_top)

omit [CompactSpace X] in
lemma CompatiblePartition.mixedRegularity_sectionGenerator (ha : A.CompatiblePartition V)
    {g : P → κ → Modes ι E (m:ℝ)}
    (hg : SmoothWithin n g s p) (x : X) :
    V.MixedSectionWithin n m (fun q => A.sectionGenerator m (g q)) s p x := by
  unfold sectionGenerator
  apply sum_mixedRegularity (D:=D) x (f := fun i q y => _)
  intro i
  by_cases h : x ∈ A.supportBound i
  · obtain ⟨hc, hd⟩ := ha.coord i x h
    apply Bundle.MixedSectionWithin.smul
      (MixedRegularityWithin.space ((ha.smooth i x).of_le le_top))
    apply (ha.frame_iff i x h).mpr
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact MixedRegularityWithin.of_eval hc hd.2 (hg.apply i)
  · apply Bundle.MixedSectionWithin.zero.congr
    filter_upwards [continuousWithinAt_snd ((ha.closed i).isOpen_compl.mem_nhds h)] with z hz
    rw [ha.vanish i _ hz, zero_smul]

omit [FiniteDimensional ℝ E] in
private lemma masked {a : E ≃L[ℝ] E} {b : ℝ} {u v : E} {S : Prop}
    (h : S → u = a.symm v) (h0 : ¬ S → b = 0) : b • a u = b • v := by
  by_cases s : S
  · rw [h s, a.apply_symm_apply]
  · rw [h0 s, zero_smul, zero_smul]

lemma CompatiblePartition.lift (ha : A.CompatiblePartition V) {F : P → X → E}
    (hF : ∀ x, V.MixedSectionWithin n m F s p x) :
    ∃ g : P → κ → Modes ι E (m:ℝ), SmoothWithin n g s p ∧
      ∀ᶠ q in 𝓝[insert p s] p, A.sectionGenerator m (g q) = F q := by
  choose g hg he using fun i => exists_modes_of_mixedRegularityWithin ha.dim
    ((ha.closed i).isCompact) (ha.coord i) (ha.inj i)
    (fun x h => (ha.frame_iff i x h).mp (hF x))
  refine ⟨fun q i => g i q, smoothWithin_pi.mpr hg, ?_⟩
  have h : ∀ᶠ q in 𝓝[insert p s] p, ∀ i x, x ∈ A.supportBound i →
      (g i q).eval (A.chart i x) = (A.frame i x).symm (F q x) := by
    refine eventually_all.mpr fun i => ?_
    have h := ((ha.closed i).isCompact).mem_prod_nhdsSet_of_forall (he i)
    obtain ⟨r, hr, t, ht, h⟩ := mem_prod_iff.mp h
    exact mem_of_superset hr fun q hq x hx =>
      @h (q,x) ⟨hq, subset_of_mem_nhdsSet ht hx⟩
  filter_upwards [h] with q hq
  funext x
  calc
    A.sectionGenerator m (fun i => g i q) x = ∑ i, A.cutoff i x • F q x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact masked (hq i x) (ha.vanish i x)
    _ = F q x := by rw [← Finset.sum_smul, ha.one, one_smul]

omit [FiniteDimensional ℝ D] [DimensionLEFour D] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
private lemma ev_exists (ha : A.CompatiblePartition V) (m : ℕ) [HighOrder m] (x : X) :
    ∃ L : (κ → Modes ι E (m:ℝ)) →L[ℝ] E, ∀ u, L u = A.sectionGenerator m u x := by
  refine ⟨∑ i, A.cutoff i x • (A.frame i x).toContinuousLinearMap.comp
    ((mev (highReg ha.dim) (A.chart i x)).comp (ContinuousLinearMap.proj i)), ?_⟩
  intro u
  rw [sum_apply]
  rfl

lemma CompatiblePartition.range (ha : A.CompatiblePartition V) (f : X → E) :
    (∀ x, V.MixedSection ⊤ m (fun (_:ℝ) => f) 0 x) ↔ ∃ u, A.sectionGenerator m u = f := by
  constructor
  · intro hf
    obtain ⟨g, -, he⟩ := ha.lift hf
    exact ⟨g 0, he.self_of_nhdsWithin (mem_insert _ _)⟩
  · rintro ⟨u, rfl⟩
    exact ha.mixedRegularity_sectionGenerator (g := fun _ => u) smoothWithin_const

theorem CompatiblePartition.sobolev_iff (ha : A.CompatiblePartition V) (f : X → E) :
    V.SobolevSection m f ↔ ∀ x, V.MixedSection ⊤ m (fun (_:ℝ) => f) 0 x := by
  rw [Bundle.sob_def]
  apply fallbackRK_iff
  choose ev he using ev_exists ha m
  apply HasHilbertTopology.of_hilbertizable ev
  intro f
  simp_rw [ha.range f, he, funext_iff]

lemma CompatiblePartition.sobolev_sectionGenerator (ha : A.CompatiblePartition V) (u) :
    V.SobolevSection m (A.sectionGenerator m u) :=
  ((ha.sobolev_iff _).trans (ha.range _)).mpr ⟨u, rfl⟩

theorem CompatiblePartition.clm (ha : A.CompatiblePartition V) (m : ℕ) [HighOrder m] :
    ∃ L : (κ → Modes ι E (m:ℝ)) →L[ℝ] V.SobolevSections m,
      (∀ u, (L u).val = A.sectionGenerator m u) ∧
      ∃ R : V.SobolevSections m →L[ℝ] (κ → Modes ι E (m:ℝ)), Function.RightInverse R L := by
  choose ev he using ev_exists ha m
  let L : (κ → Modes ι E (m:ℝ)) →L[ℝ] V.SobolevSections m :=
    HilbertSections.lift ev (fun u => by simp only [he]; exact ha.sobolev_sectionGenerator u)
  refine ⟨L, fun u => funext fun x => he _ _, ?_⟩
  have hL : Function.Surjective L := by
    intro v
    obtain ⟨u, hu⟩ := ((ha.sobolev_iff _).trans (ha.range _)).mp v.property
    exact ⟨u, HilbertSections.ext fun x => (he _ _).trans (congrFun hu x)⟩
  exact split_hilbertizable L hL

lemma CompatiblePartition.mixedRegularity_iff (ha : A.CompatiblePartition V) {F : P → X → E} :
    (∀ x, V.MixedSectionWithin n m F s p x) ↔
    (∀ᶠ q in 𝓝[insert p s] p, V.SobolevSection m (F q)) ∧
    SmoothWithin n (fun q => V.toSobolev m (F q)) s p := by
  obtain ⟨L, he, R, hR⟩ := ha.clm m
  constructor
  · intro h
    obtain ⟨g, hg, eq⟩ := ha.lift h
    refine ⟨eq.mono fun q hq => hq ▸ ha.sobolev_sectionGenerator _, ?_⟩
    apply ((Smooth.of_contDiff L.contDiff).comp_smoothWithin hg).congr_of_eventuallyEq_insert
    filter_upwards [eq] with q hq
    simp only [Function.comp_apply]
    rw [← hq, ← he, Bundle.toSobolev_val]
  · rintro ⟨h, hs⟩ x
    apply (ha.mixedRegularity_sectionGenerator ((Smooth.of_contDiff R.contDiff).comp_smoothWithin hs) x).congr
    rw [nhdsWithin_prod_eq]
    filter_upwards [prod_mem_prod h univ_mem] with z hz
    simp only [Function.comp_apply]
    rw [← he, hR, Bundle.val_toSobolev hz.1]

end CoordinateCover
end Yamabe.Sobolev.Atlas

end

end OAI
