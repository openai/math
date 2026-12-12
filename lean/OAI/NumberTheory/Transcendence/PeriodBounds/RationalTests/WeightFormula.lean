module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.EmbeddingWeights
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorCost
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.ExpectedCost
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ChargeSupport
import OAI.NumberTheory.Transcendence.VolumeComparison.OperatorBound
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
## Embedding weights and products

Portions are for the embeddings (coherent), PF by rational columns.
Here give equivalent data by place (`Tray`), over totally imaginary
number fields; choose either orientation per archimedean place.
In particular PF including convergence is equivalent.

Solution module (keep out of TR).

With adaptations from FieldComparison.Sample (double conjugation, mirrors),
FieldComparison.Chimney (`day_mean`), FieldComparison.Portion. Cf. also
HodgeBounds.CompositeHeights.Press, ExactCosts.Sky (completed-embedding equivalence).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open NumberField Filter MeasureTheory
open scoped Classical Matrix ComplexConjugate BigOperators
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [NumberField K]
variable {X : Type}
variable {B : ConicProfile K} {t : ℝ}

variable {d : EmbeddingChoices K}

lemma nv_injective : Function.Injective (nv (K := K)) :=
  fun _ _ e => FinPlace.abv_injective (congrArg (@OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν K _) e)

lemma finite_iff (c : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K) : ExactCosts.FinitePlace c ↔ ∃ u, nv u = c := by
  refine ⟨?_, by rintro ⟨u,rfl⟩; exact nv_finite u⟩
  rintro ⟨p, σ, rfl⟩
  cases e : (Emb.ofCompleted (some p) σ).place with
  | inf _ =>
    simpa using congrArg Place.base e
  | fin u =>
    refine ⟨u, nv_eq u p σ fun k => ?_⟩
    change (Place.fin u).abv k = _
    rw [← e, Emb.place_abv, ← Emb.norm_cHom, Emb.cHom_ofCompleted]

section mirror
omit [NumberField K]

private lemma norm_mirror (σ : K →+* ℂ) (k : K) : ‖mirror σ k‖ = ‖σ k‖ :=
  Complex.norm_conj _

private lemma mk_mirror (σ : K →+* ℂ) :
    InfinitePlace.mk (mirror σ) = InfinitePlace.mk σ :=
  (InfinitePlace.mk_eq_iff.mpr (.inr rfl)).symm

private lemma perks_mirror {σ : K →+* ℂ} {P : Thermal t}
    (h : PriceBounds B none σ P) : PriceBounds B none (mirror σ) P.conjugate where
  upper L x := by
    have e : conj ∘ mirror σ ∘ x = σ ∘ x := funext fun _ => star_star _
    change P.conjugate.ρ _ _ ≤ _ * eu (conj ∘ σ ∘ x) ^ t
    rw [Thermal.conjugate_ρ, e, eu_conj]
    exact h.upper L x
  kernel LX LY M y := by
    have e : conj ∘ (M.map (mirror σ) *ᵥ y) = M.map σ *ᵥ (conj ∘ y) := by
      have k : (M.map (mirror σ)).map conj = M.map σ := Matrix.ext fun _ _ => star_star _
      funext i
      simpa only [k, Function.comp_apply] using RingHom.map_mulVec conj (M.map (mirror σ)) y i
    change P.conjugate.ρ _ _ ≤ _ * P.conjugate.ρ _ _
    rw [Thermal.conjugate_ρ, Thermal.conjugate_ρ, e, VolumeComparison.opNorm_place M none (norm_mirror σ)]
    exact h.kernel ..

private lemma kind_mirror {σ : K →+* ℂ} {μ : Measure (Thermal t)}
    (h : Kind B none t σ μ) :
    Kind B none t (mirror σ) (μ.map Thermal.conjugate) where
  invariant z := by
    let g (P : Thermal t) := P.translate z
    have e : g ∘ Thermal.conjugate = Thermal.conjugate ∘ g :=
      funext fun _ => Thermal.ext fun _ _ => rfl
    have hg : Measurable g := (Thermal.continuous_translate z).measurable
    have hc := (Thermal.continuous_conjugate (t := t)).measurable
    have hμ : μ.map g = μ := h.invariant z
    change (μ.map Thermal.conjugate).map g = _
    rw [Measure.map_map hg hc, e, ← Measure.map_map hc hg, hμ]
  perks P hP := by
    change P ∈ (μ.map Thermal.conjugate).support at hP
    rw [support_map μ Thermal.continuous_conjugate] at hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    exact perks_mirror (h.perks Q hQ)

private lemma mirror_twice (μ : Measure (Thermal t)) :
    (μ.map Thermal.conjugate).map Thermal.conjugate = μ := by
  have e : (Thermal.conjugate (t := t)) ∘ Thermal.conjugate = id :=
    funext fun P => Thermal.ext fun L x =>
      congrArg (P.ρ L) (show conj ∘ conj ∘ x = x from funext fun _ => star_star _)
  have hc := (Thermal.continuous_conjugate (t := t)).measurable
  rw [Measure.map_map hc hc, e, Measure.map_id]

end mirror

omit [NumberField K] in
private lemma sides (d : EmbeddingChoices K) (σ : K →+* ℂ) :
    ∃ a, d.emb a = σ ∨ mirror (d.emb a) = σ :=
  ⟨_, InfinitePlace.mk_eq_iff.mp (d.spec _)⟩

/-- This view loses no choices. -/
lemma serve_surjective [IsTotallyComplex K] (d : EmbeddingChoices K) :
    Function.Surjective (serve (B := B) (t := t) d) := by
  intro T
  let f (σ : K →+* ℂ) :=
    let a := InfinitePlace.mk σ
    if d.emb a = σ then (T.arch a).law else (T.arch a).law.map Thermal.conjugate
  have f_day (a) : f (d.emb a) = (T.arch a).law := by
    unfold f
    rw [d.spec]
    exact ite_eq_left rfl
  have f_night (a) : f (mirror (d.emb a)) = (T.arch a).law.map Thermal.conjugate := by
    have : mirror (d.emb a) ≠ d.emb a :=
      IsTotallyComplex.complexEmbedding_not_isReal _
    unfold f
    rw [mk_mirror, d.spec]
    exact ite_eq_right this.symm
  let C (c) := @SpreadDescent K _ c B t
  have fill (c) (hc : ExactCosts.FinitePlace c) :
      ∃ r : C c, ∀ u, nv u = c → HEq r (T.finite u) := by
    obtain ⟨u, rfl⟩ := (finite_iff _).mp hc
    refine ⟨T.finite u, fun w e => ?_⟩
    cases nv_injective e
    rfl
  choose g hg using fill

  let D : Portion B t :=
    { law := f
      prob := by
        intro σ
        obtain ⟨a, rfl|rfl⟩ := sides d σ
        · rw [f_day]; exact (T.arch a).prob
        · rw [f_night]
          exact (Measure.isProbabilityMeasure_map_iff
            Thermal.continuous_conjugate.measurable.aemeasurable).mpr (T.arch a).prob
      kind := by
        intro σ
        obtain ⟨a, rfl|rfl⟩ := sides d σ
        · rw [f_day]; exact (T.arch a).kind
        · rw [f_night]; exact kind_mirror (T.arch a).kind
      mirror := by
        intro σ
        obtain ⟨a, rfl|rfl⟩ := sides d σ
        · rw [f_day, f_night]
        · have e : mirror (mirror (d.emb a)) = d.emb a := RingHom.ext fun _ => star_star _
          rw [e, f_night, f_day, mirror_twice]
      finite := g }
  exact ⟨D, Tray.ext (funext fun a => Glow.ext (f_day a))
    (funext fun u => eq_of_heq (hg _ _ u rfl))⟩

/-! ### Weighting -/

lemma weigh (b : RPlace) (g : (K →+* completedAt b) → ℝ) (f : Place K → ℝ)
    (h : ∀ σ v, v.base = b → (∀ k, v.abv k = ‖σ k‖) → g σ = f v) :
    (𝔼 σ, g σ) =
      ∑ᶠ v, if v.base = b then v.weight * f v else 0 := by
  rw [← Emb.expect_place]
  symm
  refine Fintype.expect_equiv (Emb.completedEquiv b) _ _ (fun σ => ?_)
  rw [Emb.completedEquiv_eq]
  refine (h _ _ (Emb.base_place _) (fun k => ?_)).symm
  rw [Emb.norm_cHom, Emb.place_abv]

lemma weigh_size [Fintype X] (x : X → K) (b : RPlace) :
    (𝔼 σ : K →+* completedAt b, Real.log (size b (σ ∘ x))) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * Real.log (F v x) else 0 := by
  apply weigh _ _ (fun v => Real.log (F v x))
  intro σ v hb h
  congr 1
  cases b with
  | none =>
    rw [F, ite_eq_left hb]
    change eu _ = _
    rw [← Real.sqrt_sq (eu_nonneg _), eu_sq]
    simp only [h, Function.comp_apply]
  | some p =>
    rw [F, ite_eq_right (by simp [hb])]
    simp_rw [h]
    exact (PiLp.norm_toLp (σ ∘ x)).symm

variable (d) (D : Portion B t)

lemma weigh_ask [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K)
    (b : RPlace) :
    D.mean b L x =
      ∑ᶠ v : Place K, if v.base = b then v.weight * (serve d D).ask v L x else 0 := by
  let f := fun v => (serve d D).ask v L x
  cases b with
  | none =>
    rw [Portion.mean]
    refine weigh none (fun σ => ∫ P, Thermal.log P L (σ ∘ x) ∂(D.law σ)) f ?_
    intro σ v _ h
    obtain ⟨a, e⟩ := sides d σ
    have k : v = .inf a := by
      have he : InfinitePlace.mk σ = a := by
        rcases e with rfl|rfl <;> simp [d.spec, mk_mirror]
      rw [← he]
      exact Place.ext h
    subst v
    rcases e with rfl|rfl
    · rfl
    rw [← D.mirror, integral_map Thermal.continuous_conjugate.measurable.aemeasurable
      (Thermal.continuous_log ..).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    exact congrArg (Thermal.log P L)
      (show conj ∘ mirror (d.emb a) ∘ x = d.emb a ∘ x from funext fun _ => star_star _)
  | some p =>
    rw [Portion.mean]
    refine weigh (some p)
      (fun σ => letI := coldNorm p σ; ∫ P, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log P L x ∂(D.finiteAt p σ).law) f ?_
    intro σ v hv h
    cases v with
    | inf _ => simp at hv
    | fin u =>
      let r (c : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K) (hc : ExactCosts.FinitePlace c) :=
        letI := c; ∫ P, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log P L x ∂(D.finite c hc).law
      have rr {a b} (e : a = b) (ha hb) : r a ha = r b hb := by cases e; rfl
      exact rr (nv_eq u p σ h).symm ⟨_, _, rfl⟩ (nv_finite _)

/-! ### Signed product -/

lemma eventually_F [Fintype X] {x : X → K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, F v x = 1 := by
  filter_upwards [Place.eventually_not_isInf,
    Place.eventually_abvMax (Set.finite_range x) hx] with v hv e
  rw [F, ite_eq_right (show v.base ≠ none from hv)]
  exact e

private lemma net_nonpos_fin [Fintype X] [Nonempty X] (T : Tray B t d)
    (L : Layout Plane X) (x : X → K)
    (u : FinPlace K) (h : F (.fin u) x = 1) :
    T.net (.fin u) L x ≤ 0 := by
  let := nv u
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  unfold Tray.net
  refine mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le (sub_nonpos.mpr ?_)
  have k := (T.finite u).integral_upper L x
  rw [F_fin] at h
  rw [h, Real.log_one, mul_zero, add_zero] at k
  exact k

variable {d}

lemma Tray.eventually_net_nonpos (T : Tray B t d)
    [Finite X] [Nonempty X] (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) :
    ∀ᶠ v in cofinite, T.net v L x ≤ 0 := by
  let := Fintype.ofFinite X
  filter_upwards [Place.eventually_not_isInf, eventually_F hx] with v hv h
  cases v with
  | inf _ => exact (hv rfl).elim
  | fin u => exact net_nonpos_fin d T L x u h

private lemma fibers {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v ≤ 0)
    {g' : RPlace → ℝ} (hg : ∀ b, g' b = ∑' v : {v // v.base = b}, f v.1) :
    (Summable g' ∧ 0 ≤ ∑' b, g' b) ↔
    Summable f ∧ 0 ≤ ∑' v, f v := by
  let g := fun b => ∑' v : {v // v.base = b}, f v.1
  have e' : g' = g := funext hg
  rw [e']
  let e := Equiv.sigmaFiberEquiv (Place.base (K := K))
  have tot (h : Summable f) : ∑' v, f v = ∑' b, g b :=
    (e.tsum_eq f).symm.trans (e.summable_iff.mpr h).tsum_sigma
  constructor
  · rintro ⟨h,h'⟩
    suffices s : Summable f from ⟨s, h'.trans_eq (tot s).symm⟩
    apply Summable.of_abs
    rw [← e.summable_iff, summable_sigma_of_nonneg]
    swap; exact fun _ => abs_nonneg _
    refine ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _), h.neg.congr_cofinite ?_⟩
    filter_upwards [(eventually_cofinite.mp hf).image Place.base |>.compl_mem_cofinite] with b hb
    rw [show -g b = ∑' v : {v // v.base = b}, -f v.1 from tsum_neg.symm]
    exact tsum_congr fun v => (abs_of_nonpos
      (of_not_not fun hbad => hb ⟨v.1,hbad,v.2⟩)).symm
  · rintro ⟨h,h'⟩
    exact ⟨(e.summable_iff.mpr h).sigma, h'.trans_eq (tot h)⟩

private lemma column (b : RPlace) (f : Place K → ℝ) :
    ∑ᶠ v, (if v.base = b then f v else 0) = ∑' v : {v // v.base = b}, f v.1 := by
  have k := tsum_subtype {v | Place.base v = b} f
  symm
  refine k.trans ((tsum_congr fun v => Set.indicator_apply _ _ _).trans (tsum_eq_finsum ?_))
  exact (Place.finite_base K b).subset (fun v hv => of_not_not fun e => hv (ite_eq_right e))

variable (d)

private lemma column_net [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K)
    (b : RPlace) :
    D.mean b L x - B.log L x =
      ∑' v : {v // v.base = b}, (serve d D).net v.1 L x := by
  have e := Place.sum_weight_base K b
  rw [column] at e
  rw [weigh_ask d, column, ← one_mul (B.log ..), ← e,
      ← tsum_mul_right, ← Summable.tsum_sub]
  · exact tsum_congr fun _ => (mul_sub ..).symm
  all_goals exact summable_of_hasFiniteSupport (Set.toFinite _)

/-- PF interchangeable between places and rational columns, summability included. -/
lemma pf_iff :
    D.PF ↔ (serve d D).PF := by
  unfold Portion.PF Tray.PF
  refine forall_congr' fun X => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun L => forall_congr' fun x => forall_congr' fun hx => ?_
  exact fibers (Tray.eventually_net_nonpos (serve d D) L hx) (column_net d D L x)

theorem lateSign : LateSign := @Tray.eventually_net_nonpos

theorem scaleActs : ScaleActs where
  nv_injective := @nv_injective
  finite_iff := @finite_iff
  weigh_size := @weigh_size
  weigh_ask := @weigh_ask
  serve_surjective := @serve_surjective
  pf_iff := @pf_iff
  eventually_F := @eventually_F

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
