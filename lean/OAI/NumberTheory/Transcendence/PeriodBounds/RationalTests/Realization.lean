module

public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.LabelBounds
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Dilation
import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.LabelTest
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.InfinitePlaces
import all OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.ContinuousExtension
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale

-- extension from hidden extension-for-admissibles machinery

/-!
## Materialization and Theorem A.1

Turn the sharp quotes into actual thermal prices.
For the law: on restricting the prices back to K,
the compact price space embeds. We want exactly the law
given by the Fund; know the support of that law
at each place consists of prices in the image.
Just pull the law back along the embedding.

`priceRealization_holds` arranges the dependencies for Theorem A.1
(*Arithmetic estimates*):

* A minimal price in the plane over a number field,
  existence by Planar, with a corresponding ConicProfile by ProfileSpan.
* Height obstruction, enabling the Fund.
* The relay principle, for cashing in labels.
* We have a Fund with prices that can be materialized.
  Pullback gives us actual prices satisfying the product formula.
* Closing the argument uses Pin.portionScale for the other temperatures.

Unlike the exposition here, Theorem A.1 states this all in the
simple form of existence of Prices data.

Adapting especially Schanuel.ThermalPrice.Kernel (`materialize`),
with density as in CurvePeriods.Armory.Path.
Until the N26 edit this was by those mechanisms directly
(and similarly through PadicSchanuel.LocalWeights.PlaceWeights in the finite case).
Now in both cases: from redemption as before (CostBounds),
the label test (Strike) gives the direct sum rule on quotes.
At infinity apply the extension machinery (Liquid);
adapting also Schanuel.ThermalPrice.ContinuousExtension for the product law there.
Materialize through vessel acts (Clay, MetricComparison).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

open NumberField OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay Filter Topology MeasureTheory

lemma ae_support {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    (μ : Measure D) [μ.Regular] : μ.support ∈ ae μ := by
  by_contra h
  obtain ⟨U, sub, c, p⟩ := μ.isOpen_compl_support.exists_lt_isCompact
    (pos_iff_ne_zero.mpr h)
  refine p.ne' (c.measure_zero_of_nhdsWithin ?_)
  intro x hx
  obtain ⟨V,hV,n⟩ := Measure.notMem_support_iff_exists.mp (sub hx)
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV,n⟩

variable [NumberField K]
variable {B : ConicProfile K}

private lemma castLaw (d : Fund B) (v : Place K)
    {D : Type*} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
    {f : D → Slip K} (c : Continuous f) (inj : Function.Injective f)
    (realize : ∀ w ∈ d.law.support, w.slip v ∈ Set.range f)
    (shift : Plane → D → D)
    (cont : ∀ z, Continuous (shift z))
    (eqv : ∀ z p, f (shift z p) = (f p).shift z) :
    ∃ μ : Measure D,
      IsProbabilityMeasure μ ∧
      (∀ z, μ.map (shift z) = μ) ∧
      (∀ p ∈ μ.support, Quote B v 1 (f p)) ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K),
        (∫ p, Real.log ((f p).ρ L x) ∂μ) = ∫ w, w.ask v L x ∂d.law := by
  let g (w : Whole B) := w.slip v
  have mg : Measurable g := (Whole.continuous_slip ..).measurable
  have fme := (c.isClosedEmbedding inj).measurableEmbedding
  let μ := (d.law.map g).comap f
  have : IsProbabilityMeasure (d.law.map g) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  have ae : Set.range f ∈ MeasureTheory.ae (d.law.map g) :=
    (mem_ae_map_iff mg.aemeasurable fme.measurableSet_range).mpr
      (mem_of_superset (ae_support _) realize)
  have e : μ.map f = d.law.map g :=
    (fme.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem ae)
  refine ⟨μ,fme.isProbabilityMeasure_comap ae,?_,?_,?_⟩
  · intro z
    apply fme.map_injective
    have mt := (Slip.continuous_shift (D := K) z).measurable
    rw [Measure.map_map c.measurable (cont z).measurable,
        show f ∘ shift z = Slip.shift z ∘ f from funext (eqv z),
        ← Measure.map_map mt c.measurable, e, Measure.map_map mt mg,
        show Slip.shift z ∘ g = g ∘ Whole.spin z from rfl,
        ← Measure.map_map mg (Whole.continuous_spin z).measurable, d.spin]
  · intro p hp
    have h := (compact_stockpile B v).isClosed
    apply (pile B v).valid
    refine Measure.support_subset_of_isClosed (h.preimage c) ?_ hp
    rw [← mem_ae_map_iff c.measurable.aemeasurable h.measurableSet, e,
      mem_ae_map_iff mg.aemeasurable h.measurableSet]
    exact Eventually.of_forall fun w => (w v).property
  · intro X _ _ L x
    let r (q : Slip K) := Real.log (q.ρ L x)
    have m : Measurable r := (Slip.continuous_ρ ..).measurable.log
    exact (fme.integral_map (g := r)).symm.trans
      ((congrArg (fun ν => ∫ q, r q ∂ν) e).trans (integral_map mg.aemeasurable m.aestronglyMeasurable))

private lemma fund_direct (relay : Principle) (d : Fund B) {w} (hw : w ∈ d.law.support)
    (v : Place K) (s : Finset Plane) :
    Direct v 1 s (w.slip v) := by
  refine (w.quote v).direct_of_labels zero_lt_one ?_ s
  intro u hu
  cases v with
  | inf a =>
    rw [← (w.coin_spec a).2, ray_val, shared_map, shiftRate, ite_eq_left (by rfl)]
    exact d.coin_sharp a relay hw u hu
  | fin c =>
    rw [← (w.note_spec c).2, dust_val, shared_map, shiftRate, ite_eq_right (by simp), add_zero]
    exact d.note_sharp c relay hw u hu

variable {t : ℝ}

section Stars
variable (a : InfinitePlace K)

def starView (P : Thermal t) : Slip K :=
  fun j => P.ρ j.layout (a.embedding ∘ j.val)

omit [NumberField K] in
lemma starView_val (P : Thermal t) [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    (starView a P).ρ L x = P.ρ L (a.embedding ∘ x) := rfl

omit [NumberField K] in
lemma starView_cont : Continuous (starView (t := t) a) :=
  (Slip.continuous_iff _).mpr fun _ _ => Thermal.continuous_ρ continuous_id _ continuous_const

variable [IsTotallyComplex K]

open Place.Infinity in
lemma dense_star : DenseRange a.embedding := by
  have h := IsTotallyComplex.isComplex a
  have e : (⇑(equivComplex h)) ∘ algebraMap K (Place.inf a).Completion = a.embedding :=
    funext (equivComplex_algebraMap h)
  rw [← e]
  exact (equivComplex h).surjective.denseRange.comp
    (Place.inf a).denseRange_algebraMap (isometry_equivComplex h).continuous

private lemma densely (X : Type) :
    DenseRange (fun x : X → K => a.embedding ∘ x) :=
  DenseRange.piMap (fun _ => dense_star a)

lemma starInj : Function.Injective (starView (t := t) a) := by
  intro P Q e
  refine Thermal.ext fun {X} _ _ L => congrFun ((densely a X).equalizer
    (P.continuous L) (Q.continuous L) ?_)
  exact funext fun x => congrArg (fun q => q.ρ L x) e

lemma perks_of_quote (P : Thermal t) (h : Quote B (.inf a) t (starView a P)) :
    PriceBounds B none a.embedding P where
  upper L x := by
    have up := h.upper L x
    rw [cap,F_inf] at up
    exact up
  kernel := by
    intro X Y _ _ _ _ L N M
    let c := B.ρ (L.prod N) (vec M) * op (.inf a) M ^ t
    suffices ∀ y, P.ρ L (M.map a.embedding *ᵥ y) ≤ c * P.ρ N y from this
    intro y
    refine (densely a Y).induction_on y (isClosed_le
      ((P.continuous L).comp (by fun_prop))
      (continuous_const.mul (P.continuous N))) (fun x => ?_)
    have e := funext (a.embedding.map_mulVec M x)
    rw [← e]
    exact h.inheritOp L (Set.subset_univ _) N (Set.subset_univ _) M x

/-- Globally extend an all-site quote. Apply the extension machinery
to each layout on its own footprint. This gives a continuous extension,
which (again by the machinery) per footprint satisfies ArchLimitData. -/
private lemma overflow {r : Slip K} (h : Quote B (.inf a) t r) (ht : 0 < t) :
    ∃ p : Slip ℂ,
      (∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X), Continuous (p.ρ L)) ∧
      (∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) x,
        p.ρ L (a.embedding ∘ x) = r.ρ L x) ∧
      ∀ s, After.ArchLimitData B (.inf a) t s a.embedding .arch (r.cut s) p := by
  have := envelope_holds
  have res s : After.PriceExtension B (.inf a) t s a.embedding .arch :=
    After.arch ht (dense_star a) a.norm_embedding_eq
  let q s : Ad B (.inf a) t s := ⟨r.cut s, h.cut s⟩
  have step (X : Type) [Finite X] [Nonempty X] (L : Layout Plane X) :
      ∃ f, Continuous f ∧ ∀ x, f (a.embedding ∘ x) = r.ρ L x := by
    let s := L.finite_supp.toFinset
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨f, c, e⟩ := After.extend_one (res s) L
    refine ⟨f (q s), c.comp (continuous_const.prodMk continuous_id), fun x => ?_⟩
    simpa [q, Slip.cut_ρ, hL] using e hL (q s) x
  choose f c e using step
  let p : Slip ℂ := fun j => f _ j.layout j.val
  refine ⟨p, fun L => c _ L, fun L => e _ L, fun s => After.melt (R := res s) (p := q s)
    ⟨fun L => c _ L, fun L hL x => ?_⟩⟩
  exact (e _ L x).trans (by simp [q, Slip.cut_ρ, hL])

private lemma star_realize (relay : Principle) (d : Fund B) {w} (hw : w ∈ d.law.support) :
    w.slip (.inf a) ∈ Set.range (starView (t := 1) a) := by
  have h := w.quote (.inf a)
  obtain ⟨p, c, agree, melt⟩ := overflow a h zero_lt_one
  have hs {X : Type} [Finite X] (L : Layout Plane X) :
      L.supp ⊆ (L.finite_supp.toFinset : Set Plane) := by simp
  have g : FilteredBounds B a.embedding 1 p := {
    dense := dense_star a
    tpos := zero_lt_one
    nn L x := by
      by_cases h : x = 0
      · rw [h, (melt _).zero L (hs L)]
      · exact ((melt _).pos L (hs L) h).le
    pos L := (melt _).pos L (hs L)
    zero L := (melt _).zero L (hs L)
    smul L x z := (melt _).smul L (hs L) z x
    cont := c
    prod {I} _ {A} _ _ L x := by
      -- Adapting ModelComparison.prod
      refine (DenseRange.piMap fun i => densely a (A i)).induction_on x
        (isClosed_eq ((c _).comp ?_)
          (continuous_finsetProd _ fun i _ => (c _).comp (continuous_apply i))) ?_
      · unfold tpi
        fun_prop
      · intro y
        change p.ρ _ (tpi fun i => a.embedding ∘ y i) = ∏ i, p.ρ _ (a.embedding ∘ y i)
        rw [← comp_tpi]
        simp only [agree]
        exact h.prod L (fun _ => Set.subset_univ _) y
    kernel L N M y := by
      have H := (melt (L.finite_supp.toFinset ∪ N.finite_supp.toFinset)).inheritOp
        L (by intro i hi; simp [hi]) N (by intro i hi; simp [hi]) M y
      rwa [op_inf, VolumeComparison.opNorm_none] at H
    direct {X} _ _ {s L I} _ {x} hx hne hL := by
      have hwid := add_pos_of_nonneg_of_pos (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg s)
        (half_pos (show (0 : ℝ) < 1 by norm_num))
      have H := (melt s).direct L hL (width s + 1/2) x (by
        intro z hz
        have block : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L z := fun _ ha _ _ _ _ r h g =>
          hx _ ha _ _ _ _ r (mt (hz _ _) h) (mt (hz _ _) g)
        simp only [Slip.cut_ρ, ite_eq_left hL]
        have eq := fund_direct relay d hw (.inf a) s s le_rfl hne L hL z block
        rwa [shiftRate, ite_eq_left (by rfl)] at eq)
      rwa [OAI.NumberTheory.Transcendence.TensorRate.SoftEq, ite_eq_left hwid] at H
  }
  obtain ⟨P,e⟩ := g.thermal
  exact ⟨P, Slip.agree (fun L x => (e ..).trans (agree L x))⟩

private lemma glow (relay : Principle) (d : Fund B) :
    ∃ G : Glow B 1 a.embedding,
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
        (∫ P, P.log L (a.embedding ∘ x) ∂G.law) = ∫ w, w.ask (.inf a) L x ∂d.law := by
  obtain ⟨μ,_,shift,good,e⟩ := castLaw d (.inf a) (starView_cont a) (starInj a)
    (fun _ => star_realize a relay d)
    _ Thermal.continuous_translate (fun _ P =>
      Slip.agree (fun _ _ => P.translate_ρ ..))
  exact ⟨⟨μ,shift,fun _ h => perks_of_quote _ _ (good _ h)⟩, e⟩

end Stars

section
variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K]

def finView (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t) : Slip K :=
  fun j => P.ρ j.layout j.val

omit [NumberField K] in
lemma finView_val (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t) [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    (finView P).ρ L x = P.ρ L x := rfl

omit [NumberField K] in
lemma finView_cont : Continuous (finView (t := t) (K := K)) :=
  (Slip.continuous_iff _).mpr fun _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_const_ρ ..

omit [NumberField K] in
lemma finInj : Function.Injective (finView (t := t) (K := K)) :=
  fun _ _ e => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ext fun L x => congrArg (fun q => q.ρ L x) e

end

open OAI.NumberTheory.Transcendence.PadicSchanuel

section
variable (c : FinPlace K)

private lemma fin_realize (relay : Principle) (d : Fund B) {w} (hw : w ∈ d.law.support) :
    letI := nv c
    w.slip (.fin c) ∈ Set.range (finView (t := 1)) := by
  let := nv c
  have h := w.quote (.fin c)
  let q := w.slip (.fin c)
  have H : ThermalConstraints B 1 q := {
    tpos := zero_lt_one
    nn := h.nn
    zero := h.zero
    prod L := h.prod L (fun _ => Set.subset_univ _)
    kernel L N M y := by
      rw [← op_fin]
      exact h.inheritOp L (Set.subset_univ _) N (Set.subset_univ _) M y
    direct {X} _ _ {s L I} _ {x} hx hs hL hwid := by
      have eq := fund_direct relay d hw (.fin c) s s le_rfl hs L hL x hx
      rwa [shiftRate, ite_eq_right (by simp), add_zero, OAI.NumberTheory.Transcendence.TensorRate.SoftEq, ite_eq_left hwid] at eq
    peak {X} _ _ {s L I} _ _ {x} hx hs hL hwid := by
      have eq := fund_direct relay d hw (.fin c) s s le_rfl hs L hL x hx
      rw [shiftRate, ite_eq_right (by simp), add_zero, hwid, OAI.NumberTheory.Transcendence.TensorRate.SoftEq, ite_eq_right (lt_irrefl _)] at eq
      obtain ⟨j,hj⟩ := Finite.exists_max (fun i => q.ρ L (x i))
      exact ⟨j, le_antisymm ((eq _).mpr ⟨h.nn .., hj⟩) (((eq _).mp le_rfl).2 j)⟩
  }
  obtain ⟨P, e⟩ := H.thermal
  exact ⟨P, Slip.agree (fun _ _ => e ..)⟩

private lemma icicle (relay : Principle) (d : Fund B) :
    letI := nv c
    ∃ G : SpreadDescent K B 1, ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      (∫ P, P.log L x ∂G.law) = ∫ w, w.ask (.fin c) L x ∂d.law := by
  let := nv c
  obtain ⟨μ,_,shift,good,e⟩ := castLaw d (.fin c) finView_cont finInj
    (fun _ => fin_realize c relay d)
    _ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_translate (fun _ P => Slip.agree (fun _ _ => P.translate_ρ ..))
  refine ⟨⟨μ,shift,fun P h {_} _ _ L x => ?_⟩, e⟩
  have up := (good P h).upper L x
  rw [cap,F_fin] at up
  exact up

end

variable [IsTotallyComplex K]

theorem Fund.act (d : Fund B) (relay : Principle) :
    ∃ D : Portion B 1, D.PF := by
  choose g eg using fun a => glow a relay d
  choose h eh using fun c => icicle c relay d
  let T : Tray B 1 (north K) := ⟨g,h⟩
  obtain ⟨D,e⟩ := serve_surjective _ T
  refine ⟨D,?_⟩
  rw [pf_iff (north K),e]
  intro X _ _ L x hx
  have read : (fun v => T.net v L x) = d.net L x := by
    ext v
    rw [Tray.net,Fund.net,d.earned_eq]
    congr 2
    cases v with
    | inf a => exact eg ..
    | fin c => exact eh ..
  rw [read]
  exact d.pf L hx

theorem portions {p : TensorPrice.Price K Plane} (hp : HeightBound.Height p)
    (hm : Matches p B) (relay : Principle) {t : ℝ} (ht : 0 < t) :
    ∃ D : Portion B t, D.PF := by
  obtain ⟨d⟩ := fund hp hm
  obtain ⟨D,hD⟩ := d.act relay
  exact VolumeComparison.Concentration.portionScale zero_lt_one D hD t ht

omit [NumberField K] [IsTotallyComplex K] in
lemma match_via [OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan] {p : TensorPrice.Price K Plane}
    (hp : OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice p) (σ : K →+* ℂ) :
    ∃ B : ConicProfile K, B.incl = σ ∧ Matches p B := by
  obtain ⟨v,h,h',agree⟩ := OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan.extend σ _ (OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan.nats _ hp.d hp.cone)
  exact ⟨⟨v,σ,h,h'⟩,rfl,agree⟩

omit [IsTotallyComplex K] in
lemma matchesBench [OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan] {p : TensorPrice.Price K Plane}
    (hp : OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice p) : ∃ B : ConicProfile K, Matches p B := by
  obtain ⟨B,_,agree⟩ := match_via hp (Classical.arbitrary _)
  exact ⟨B,agree⟩

/-- Theorem A.1. -/
theorem priceRealization_holds [OAI.NumberTheory.Transcendence.TensorRate.Planar] [OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan] [HeightBound.Obstruction]
    (relay : Principle) : Stock where
  available K _ _ _ := by
    obtain ⟨p,hp⟩ := OAI.NumberTheory.Transcendence.TensorRate.Planar.plane K
    obtain ⟨B,hm⟩ := matchesBench hp
    choose D pf using fun t ht => portions
      (HeightBound.Obstruction.obstruction p hp) hm relay (t := t) ht
    exact ⟨⟨B,D,pf⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
