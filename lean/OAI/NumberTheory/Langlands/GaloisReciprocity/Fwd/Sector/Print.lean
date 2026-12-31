module

public import OAI.NumberTheory.Langlands.UFrame.Diagonal
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Representing events along an ultrafilter

Assume the masses converge on a generating algebra. Each event of
the target space can be represented by a sequence of events in the
source spaces: the extension of the constant representation on the
algebra, by density in measure distance.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open scoped symmDiff

variable {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    {u : UFrame I} {σ : I → Measure X} {σ' : Measure X}


structure Atlas (X : Type) [MeasurableSpace X] [TopologicalSpace X] where
  sets : Set (Set X)
  algebra : IsSetAlgebra sets
  gen : MeasurableSpace.generateFrom sets = ‹MeasurableSpace X›
  small (x : X) (n) : n ∈ 𝓝 x → ∃ a ∈ sets, a ∈ 𝓝 x ∧ a ⊆ n

structure Chart (u : UFrame I) (σ : I → Measure X) (σ' : Measure X) extends Atlas X where
  prob (i) : IsProbabilityMeasure (σ i)
  target : IsProbabilityMeasure σ'
  converges {s} : s ∈ sets → Tendsto (fun i => (σ i).real s) u.f (𝓝 (σ'.real s))


namespace Atlas

variable (a : Atlas X) {s t : Set X}

theorem meas (hs : s ∈ a.sets) : MeasurableSet s :=
  a.gen ▸ MeasurableSpace.measurableSet_generateFrom hs

theorem symm (hs : s ∈ a.sets) (ht : t ∈ a.sets) : s ∆ t ∈ a.sets :=
  a.algebra.union_mem (a.algebra.sdiff_mem hs ht) (a.algebra.sdiff_mem ht hs)

theorem pi : IsPiSystem a.sets :=
  fun _ hs _ ht _ => a.algebra.inter_mem hs ht

theorem approx (μ : Measure X) [IsFiniteMeasure μ] (hs : MeasurableSet s) {ε : ℝ}
    (he : 0 < ε) : ∃ t ∈ a.sets, μ.real (t ∆ s) < ε := by
  obtain ⟨t,ht,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    a.algebra.isSetRing
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr a.algebra.univ_mem, by simp⟩
    a.gen.symm hs (ENNReal.ofReal_pos.mpr he)
  exact ⟨t,ht,(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp h⟩

open TopologicalSpace

theorem lower_rect [SecondCountableTopology X]
    {μ : I → Measure (X × X)} {ν : Measure (X × X)}
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]
    (h : ∀ s ∈ a.sets, ∀ t ∈ a.sets,
      Tendsto (fun i => (μ i).real (s ×ˢ t)) u.f (𝓝 (ν.real (s ×ˢ t))))
    {G} (hg : IsOpen G) {ε : ℝ} (he : ∀ᶠ i in u.f, (μ i).real G ≤ ε) :
    ν.real G ≤ ε := by
  by_contra! hc
  obtain ⟨i,hi⟩ := he.exists
  let r : NNReal := ⟨ε, measureReal_nonneg.trans hi⟩
  let p : ProbabilityMeasure (X × X) := ⟨ν,inferInstance⟩
  let S := image2 (· ×ˢ ·) a.sets a.sets
  obtain ⟨T,ts,lt,sub⟩ := p.exists_lt_measure_biUnion_of_isOpen (S := S)
    (by
      rintro G hG ⟨x,y⟩ hxy
      obtain ⟨g,gx,k,ky,gk⟩ := mem_nhds_prod_iff.mp (hG.mem_nhds hxy)
      obtain ⟨s,hs,sx,sg⟩ := a.small _ _ gx
      obtain ⟨t,ht,ty,tk⟩ := a.small _ _ ky
      exact ⟨_, ⟨s,hs,t,ht,rfl⟩, prod_mem_nhds sx ty, (prod_mono sg tk).trans gk⟩)
    hg (show r < p G from hc)
  have h' := (a.pi.prod a.pi).tendsto_measureReal_biUnion (μ := μ) (ν := ν) (l := u.f) ts
    (by rintro _ ⟨s,hs,t,ht,rfl⟩; exact (a.meas hs).prod (a.meas ht))
    (by rintro _ ⟨s,hs,t,ht,rfl⟩; exact h s hs t ht)
  change ε < ν.real _ at lt
  exact lt.not_ge (le_of_tendsto h' (he.mono fun _ hk => (measureReal_mono sub).trans hk))

end Atlas

omit [TopologicalSpace X] in
theorem diff_bound (μ : Measure X) [IsFiniteMeasure μ] (s t : Set X) :
    dist (μ.real s) (μ.real t) ≤ μ.real (s ∆ t) := by
  have h (s t : Set X) : μ.real s ≤ μ.real t + μ.real (s ∆ t) :=
    (measureReal_mono (show s ⊆ t ∪ (s ∆ t) by grind)).trans (measureReal_union_le ..)
  rw [Real.dist_eq, abs_sub_le_iff]
  have h' := h t s
  rw [symmDiff_comm] at h'
  constructor <;> linarith [h s t]

namespace Chart

variable (a : Chart u σ σ')

structure Rep (s : I → Set X) (s' : Set X) : Prop where
  meas (i) : MeasurableSet (s i)
  target : MeasurableSet s'
  approx (ε : ℝ) : 0 < ε → ∃ t ∈ a.sets, σ'.real (t ∆ s') < ε ∧
    ∀ᶠ i in u.f, (σ i).real (t ∆ s i) < ε

theorem rep {s} (hs : s ∈ a.sets) : a.Rep (fun _ => s) s :=
  ⟨fun _ => a.meas hs, a.meas hs, fun ε he =>
    ⟨s,hs,by simpa, .of_forall fun _ => by simpa⟩⟩

theorem exists_rep [u.CI] {s} (hs : MeasurableSet s) : ∃ t, a.Rep t s := by
  have := a.target
  obtain ⟨e,_,ep,et⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose t ht hn using fun n => a.approx σ' hs (ep n)
  obtain ⟨f,hf⟩ := u.diagonal_countable atTop
    (fun n m i => (σ i).real (t n ∆ t m) < 2 * e n) (fun n => by
      filter_upwards [et.eventually (gt_mem_nhds (ep n))] with m hm
      refine (a.converges (a.symm (ht n) (ht m))).eventually (gt_mem_nhds ?_)
      apply (measureReal_symmDiff_le (t := s) _).trans_lt
      rw [symmDiff_comm s]
      change e m < e n at hm
      linarith [hn n, hn m])
  refine ⟨fun i => t (f i), fun i => a.meas (ht _), hs, fun ε he => ?_⟩
  obtain ⟨n,hen⟩ : ∃ n, e n < ε/2 := (et.eventually (gt_mem_nhds (half_pos he))).exists
  exact ⟨_,ht n,(hn n).trans (by linarith), (hf n).mono fun _ h => h.trans (by linarith)⟩

namespace Rep

variable {a} {s t : I → Set X} {s' t' : Set X}

theorem converges (h : a.Rep s s') :
    Tendsto (fun i => (σ i).real (s i)) u.f (𝓝 (σ'.real s')) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨t,ht,e',e⟩ := h.approx (ε/3) (by positivity)
  filter_upwards [e, Metric.tendsto_nhds.mp (a.converges ht) (ε/3) (by positivity)] with i hi hi'
  have := a.target
  have := a.prob i
  apply (dist_triangle4 _ ((σ i).real t) (σ'.real t) _).trans_lt
  rw [dist_comm ((σ i).real (s i))]
  linarith [diff_bound (σ i) t (s i), diff_bound σ' t s']

theorem compl (h : a.Rep s s') : a.Rep (fun i => (s i)ᶜ) s'ᶜ := by
  refine ⟨fun i => (h.meas i).compl, h.target.compl, fun ε he => ?_⟩
  obtain ⟨t,ht,e⟩ := h.approx ε he
  exact ⟨_,a.algebra.compl_mem ht, by simp_rw [compl_symmDiff_compl]; exact e⟩

theorem inter (h : a.Rep s s') (g : a.Rep t t') :
    a.Rep (fun i => s i ∩ t i) (s' ∩ t') := by
  refine ⟨fun i => (h.meas i).inter (g.meas i), h.target.inter g.target, fun ε he => ?_⟩
  obtain ⟨v,hv,e',e⟩ := h.approx _ (half_pos he)
  obtain ⟨w,hw,d',d⟩ := g.approx _ (half_pos he)
  have H {μ : Measure X} [IsProbabilityMeasure μ] {s t : Set X}
      (hs : μ.real (v ∆ s) < ε/2) (ht : μ.real (w ∆ t) < ε/2) :
      μ.real ((v ∩ w) ∆ (s ∩ t)) < ε :=
    (measureReal_mono (show _ ⊆ (v ∆ s) ∪ (w ∆ t) by grind)).trans_lt
      ((measureReal_union_le ..).trans_lt (by linarith))
  have := a.target
  have := a.prob
  exact ⟨_,a.algebra.inter_mem hv hw, H e' d', (e.and d).mono fun _ h => H h.1 h.2⟩

theorem union (h : a.Rep s s') (g : a.Rep t t') :
    a.Rep (fun i => s i ∪ t i) (s' ∪ t') := by
  simpa only [← compl_union, compl_compl] using (h.compl.inter g.compl).compl

theorem symm (h : a.Rep s s') (g : a.Rep t t') :
    a.Rep (fun i => s i ∆ t i) (s' ∆ t') :=
  (h.inter g.compl).union (g.inter h.compl)

end Rep
end Chart
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

/-!
## Ultralimit tape printing

For a chart and a tower at each index. Assume offers of arbitrary
accuracy at uniformly bounded cost (on chart events). Then all
slots are tight through trimming, as will be shown by the Stage
Rebase UL infrastructure. This API is for the terminal Select stage;
here we needn't carry explicit passage data, just ability to transfer
offers and open-set lens upper bounds.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections

variable {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    {u : UFrame I} {σ : I → Measure X} {ν : Measure X}
    {L : ℝ} {R : I → Arith} {S : Arith} {U : Set Nat.Primes}
    {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
    {t : ∀ i, SlotTape (R i) L X} {t' : SlotTape S L X}
    {a : Chart u σ ν} {w : ℝ} {B C : Box L}

structure Album (a : Chart u σ ν) (P : ∀ i, PrimePlaces (R i)) (U : Set Nat.Primes)
    (w : ℝ) (t : ∀ i, SlotTape (R i) L X) : Prop where
  valid (i) : (t i).Valid (P i) U (σ i)
  width (i) : (t i).width = w
  mult (i) : (t i).mult = 1
  bound {B : Box L} : RatBox B → B.mass < w → ∀ {s}, s ∈ a.sets →
    ∀ ε > 0, ∃ M, ∀ᶠ i in u.f, (t i).Offer B s ε M


/-- Transfer properties on one width. -/
structure Print (a : Chart u σ ν) (P : ∀ i, PrimePlaces (R i)) (Q : PrimePlaces S)
    (U : Set Nat.Primes) (t : ∀ i, SlotTape (R i) L X) (t' : SlotTape S L X) : Prop where
  paid {B : Box L} {c} : B.mass ≤ t'.width →
    (∀ᶠ i in u.f, Paid (t i).base ((t i).slot B) c) → Paid t'.base (t'.slot B) c
  offer {B : Box L} {s ε c} : B.mass < t'.width → s ∈ a.sets →
    (∀ᶠ i in u.f, (t i).Offer B s ε c) → t'.Offer B s ε c
  lens {p j B C r} : t'.Reads U p j B C r → ∀ {s ε}, IsOpen s →
    (∀ᶠ i in u.f, ((t i).lensPair (P i) p r B C).law.real s ≤ ε) →
    (t'.lensPair Q p r B C).law.real s ≤ ε

class CanPrint : Prop where
  produce {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [PolishSpace X]
    {u : UFrame I} [u.CI] {σ : I → Measure X} {ν : Measure X}
    {D : Base} [D.Valid] {U : Set Nat.Primes} {L : ℝ}
    (a : Chart u σ ν) {T : I → ℕ → SlotTape D.R L X}
    (v : ∀ i, SlotTower D.P U (T i) (σ i))
    (alb : ∀ n : ℕ, Album a (fun _ => D.P) U (n+1) (fun i => T i n)) :
    ∃ D' : Base, D'.Valid ∧ ∃ T', SlotTower D'.P U T' ν ∧
      ∀ n, Print a (fun _ => D.P) D'.P U (fun i => T i n) (T' n)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
