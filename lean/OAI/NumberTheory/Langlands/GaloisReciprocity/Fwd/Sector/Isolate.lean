module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Retention
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Print
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Cloudlet
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Isolating independent horizon law

Along a typical flat layer selection in the scenes.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open Probability.Langlands

variable {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}


private theorem rect_dom {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {α β : ι → Measure (X × X)} {μ ν}
    (h : LawLimit α l μ) (g : LawLimit β l ν)
    (bd : ∀ u v : Set X, IsOpen u → IsOpen v → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, (α i).real (u ×ˢ v) ≤ (β i).real (u ×ˢ v) + ε)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ (s ×ˢ t) ≤ ν (s ×ˢ t) := by
  have := h.prob
  have := g.prob
  by_contra! gap
  obtain ⟨_,lo,hi⟩ := exists_between gap
  obtain ⟨U,su,ou,nu⟩ := Set.exists_isOpen_lt_of_lt _ _ lo
  obtain ⟨K,ks,c,mk⟩ := (hs.prod ht).exists_lt_isCompact hi
  have a := c.image continuous_fst
  have b := c.image continuous_snd
  obtain ⟨V,ov,cv,vu⟩ := normal_exists_closure_subset (a.prod b).isClosed ou
    ((prod_mono (image_subset_iff.mpr fun _ hx => (ks hx).1)
      (image_subset_iff.mpr fun _ hx => (ks hx).2)).trans su)
  obtain ⟨x,y,ox,oy,f,z,hv⟩ := generalized_tube_lemma a b ov cv

  have sub : K ⊆ x ×ˢ y := fun _ hk => ⟨f ⟨_,hk,rfl⟩,z ⟨_,hk,rfl⟩⟩
  have gt : ν.real (closure V) < μ.real (x ×ˢ y) :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
      ((measure_mono vu).trans_lt ((nu.trans mk).trans_le (measure_mono sub)))
  obtain ⟨p,k,w⟩ := exists_between gt
  obtain ⟨d,j,e⟩ := exists_between w
  have cl : 1 - p < ν.real (closure V)ᶜ := by
    simpa [measureReal_compl isClosed_closure.measurableSet]
  obtain ⟨i,mn,mx,hb,hp⟩ := ((Paint.open_lower h (ox.prod oy) e).and
    ((Paint.open_lower g isClosed_closure.isOpen_compl cl).and
      ((bd x y ox oy _ (sub_pos.mpr j)).and g.eventually_prob))).exists
  rw [measureReal_compl isClosed_closure.measurableSet,probReal_univ] at mx
  linarith only [mn,mx,hb, measureReal_mono (μ := β i) (hv.trans subset_closure)]


variable {s : Signal} {w : Paint r Trial} {c : r.Config}
    {k : ℕ} {τ : Layer A → Measure (Outcome k)} {δ : ℝ}
    {σ : Measure Trial} {ν : Measure (Outcome k)}

private theorem iid (h : Scenes s w τ)
    (a : LawLimit w.law c.layers σ) (b : LawLimit τ c.layers ν)
    (p : Cloudlet δ s.μ σ ν) : ν.map endpoints = σ.prod σ := by
  have g : LawLimit (fun l => (w.law l).prod (w.law l)) c.layers (σ.prod σ) := by
    let f (l : Layer A) : ProbabilityMeasure Trial := ⟨w.law l,inferInstance⟩
    have t : Tendsto f c.layers (𝓝 ⟨σ,a.prob⟩) := LawLimit.tendsto a
    exact LawLimit.of_tendsto ((ProbabilityMeasure.continuous_prod.tendsto _).comp (t.prodMk_nhds t))
  let μ := ν.map endpoints
  have := a.prob
  have : IsProbabilityMeasure μ := (b.map endsCt).prob
  have dom {x y} (hx : MeasurableSet x) (hy : MeasurableSet y) :
      μ (x ×ˢ y) ≤ (σ.prod σ) (x ×ˢ y) := by
    refine rect_dom (b.map endsCt) g (fun u v ou ov ε he => ?_) hx hy
    obtain ⟨η,hη,test⟩ := h.flat ou.measurableSet ov.measurableSet ε he
    filter_upwards [c.flat _ (w.test ou.measurableSet) η hη] with l hl
    rw [measureReal_prod_prod,Measure.real,
      Measure.map_apply endsCt.measurable (ou.prod ov).measurableSet]
    exact test l hl

  refine (Measure.prod_eq (μν := μ) fun x y hx hy => ?_).symm
  rw [← Measure.prod_prod]
  have add (ρ : Measure (Trial × Trial)) :
      ρ (x ×ˢ y) + ρ (x ×ˢ yᶜ) = ρ.fst x := by
    rw [← measure_union _ (hx.prod hy.compl),← prod_union,union_compl_self,
      Measure.fst,Measure.map_apply measurable_fst hx]
    · congr 1
      ext; simp
    · exact disjoint_left.mpr fun z u v => v.2 u.2
  have fst : μ.fst = σ := p.marginals.1
  refine le_antisymm (dom hx hy) ((ENNReal.add_le_add_iff_left
    (measure_ne_top μ (x ×ˢ yᶜ))).mp ?_)
  calc
    _ ≤ σ x := by
      rw [add_comm]
      exact (add_le_add le_rfl (dom hx hy.compl)).trans (by rw [add, Measure.fst_prod])
    _ = _ := by rw [add_comm, add, fst]


open TopologicalSpace MeasurableSpace in
theorem atlas_exists : ∃ a : Atlas Trial, a.sets.Countable := by
  have h := isBasis_countableBasis Trial
  refine ⟨⟨generateSetAlgebra (countableBasis Trial),isSetAlgebra_generateSetAlgebra,?_,?_⟩,
    countable_generateSetAlgebra (countable_countableBasis _)⟩
  · rw [generateFrom_generateSetAlgebra_eq,← h.borel_eq_generateFrom]
    exact (BorelSpace.measurable_eq (α := Trial)).symm
  · intro x n hn
    obtain ⟨t,ht,xt,sub⟩ := h.mem_nhds_iff.mp hn
    exact ⟨t,self_subset_generateSetAlgebra ht,(h.isOpen ht).mem_nhds xt,sub⟩

structure Isolation (s : Signal) (w : Paint r Trial) (τ : Layer A → Measure (Outcome k))
    (a : Atlas Trial) (c : r.Config) (σ : Measure Trial) (ν : Measure (Outcome k)) : Prop where
  prob : IsProbabilityMeasure σ
  chart {u} : u ∈ a.sets → Tendsto (fun l => (w.law l).real u) c.layers (𝓝 (σ.real u))
  square : Square σ
  lim : LawLimit τ c.layers ν
  scene : ∃ δ > 0, Scene s δ σ ν
  iid : ν.map endpoints = σ.prod σ

theorem Scenes.isolate (h : Scenes s w τ) (hs : s.Valid)
    {a : Atlas Trial} (ha : a.sets.Countable) :
    ∀ᶠ c in r.choices, ∃ σ ν, Isolation s w τ a c σ ν := by
  have := ha.to_subtype
  have := hs.prob

  filter_upwards [w.tight, eventually_countable_forall.mpr (fun i =>
      w.moment ((continuous_apply i).norm.pow 2) (fun _ => sq_nonneg _) (h.square i)),
    eventually_countable_forall.mpr (fun u : a.sets => w.event (a.meas u.property))]
    with c t m z
  obtain ⟨_,tight,e⟩ := t
  obtain ⟨σ,b⟩ := LawLimit.of_tight (u := c.layer) tight
    (e.mono fun l hl => ⟨inferInstanceAs (IsProbabilityMeasure (w.law l)),hl⟩)
  obtain ⟨δ,p,g⟩ := h.scene
  have cl l : Cloudlet δ s.μ (w.law l) (τ l) :=
    ⟨hs.prob,inferInstance,(g l).prob,(g l).single_eq_prod,(g l).near⟩
  obtain ⟨ν,lim,f⟩ := Cloudlet.limit (isTightMeasureSet_singleton (μ := s.μ)) tight
    (e.mono fun l hl => ⟨rfl,hl,cl l⟩) (LawLimit.const s.μ) b
  exact ⟨σ,ν,b.prob,fun hu => z ⟨_,hu⟩ σ b,fun i => m i σ b,lim,
    ⟨δ,p,f.scene⟩, iid h b lim f⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
