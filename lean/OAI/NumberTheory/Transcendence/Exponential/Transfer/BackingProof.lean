module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing
public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Arch
public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Finite
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-!
# Deductions at actual places from the uniform theorems

The sizes immediately imply absolute height bounds, and we pass to proportions
by counting embeddings above places. For finite savings we map through a local
embedding for each approximation, while controlling all the complex sheet tests
from hypotheses at restrictions to our number field.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing

open Tensor Tensor.Flat Arith NumberField MeasureTheory Filter
open scoped Classical

variable {I K : Type} [Field K] [NumberField K]

/-! ## Changing bounds, fields and counts -/

private lemma height_bound (j : K →+* qbar) (y : I → K) (hy : (Set.range y).Finite) :
    affineHeight (j ∘ y) ≤ size y := by
  have hy' := Place.finite_range_elim hy 1
  refine (affineHeight_map j y).le.trans ?_
  calc
    affineHeight y ≤ affineHeight y / Real.log 2 :=
      le_div_self (affineHeight_nonneg y) (Real.log_pos (by norm_num))
        ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    _ = ∑ᶠ v : Place K, v.weight * localBits y v := by
      rw [affineHeight_eq hy, Place.logHeight_eq _ hy', div_eq_mul_inv, finsum_mul]
      simp only [localBits, Real.logb, div_eq_mul_inv, mul_assoc]
    _ ≤ size y := by
      rw [Place.finsum_split, size]
      · gcongr
        let b (v : InfinitePlace K) := localBits y (.inf v)
        calc
          _ ≤ ∑ v, (Place.inf v).weight * (⨆ w, b w) :=
            Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range b).bddAbove v)
                (Place.inf v).weight_pos.le
          _ = _ := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]
      · simp only [localBits, Real.logb, div_eq_mul_inv]
        exact ((Place.hasFiniteSupport_log_abvMax hy').mul_left (fun _ => (Real.log 2)⁻¹)).mul_right
          Place.weight

private lemma count (j : K →+* qbar) {L : Type} [Field L] {ρ : ℝ} {p : (qbar →+* L) → Prop}
    (S : Finset (K →+* L))
    (h : ρ * Nat.card (K →+* L) ≤ S.card)
    (hall : ∀ φ, RingHom.comp φ j ∈ S → p φ) :
    Proportion ρ p := by
  let K' := j.toRatAlgHom.fieldRange
  let e : K ≃+* K' := j.toRatAlgHom.equivFieldRange.toRingEquiv
  let f : (K →+* L) ≃ (K' →+* L) := {
    toFun σ := σ.comp e.symm.toRingHom
    invFun σ := σ.comp e.toRingHom
    left_inv σ := by ext; simp
    right_inv σ := by ext; simp }
  refine ⟨K', .of_ringEquiv _ _ e, S.map f.toEmbedding, ?_, fun φ hφ => ?_⟩
  · rw [Finset.card_map, ← Nat.card_congr f]
    exact h
  · exact hall φ (Finset.mem_map_equiv.mp hφ)

private lemma Approx.close [Fintype I] {b : ℝ} {U V : I → ℂ}
    (h : Approx b U V) : Close b U V :=
  fun i => (PiLp.norm_apply_le (WithLp.toLp 2 (U - V)) i).trans h

variable {X : Target} {T : X.Index → K} {P B Q A H ρ g : ℝ}

private lemma Plain.direct (j : K →+* qbar) (h : Plain X T P) :
    Direct X P (j ∘ T) := by
  obtain ⟨ι, hι⟩ := h
  obtain ⟨σ, rfl⟩ := Emb.exists_comp_eq j ι
  exact ⟨σ, hι.close⟩

private lemma total_mul {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (S : Finset I) (w : I → Place K) :
    (∑ v ∈ S, (w v).weight) * Nat.card (K →+* L) = ∑ v ∈ S, ((w v).deg : ℝ) := by
  have : ((Module.finrank ℚ K : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp only [Finset.sum_mul, Place.weight, Nat.card_eq_fintype_card, Embeddings.card,
    div_mul_cancel₀ _ this]

/-! ## Archimedean savings -/

private lemma IntegerTarget.congruent (j : K →+* qbar)
    (h : IntegerTarget X T P B g H) : Congruent X B g P H (j ∘ T) := by
  obtain ⟨Y, hY, hd, hb, ι, hι⟩ := h
  obtain ⟨σ, rfl⟩ := Emb.exists_comp_eq j ι
  exact ⟨Y, hY, hd,
    fun i => (PiLp.norm_apply_le (WithLp.toLp 2 fun i => (Y i : ℝ)) i).trans hb,
    σ, hι.close⟩

private lemma model (j : K →+* qbar) (ht : size T ≤ H)
    (hall : ∀ σ : K →+* ℂ, Ticket X B (X.cost + 1) (σ ∘ T))
    (S : Finset (K →+* ℂ)) (hρ : ρ * Nat.card (K →+* ℂ) ≤ S.card)
    (hs : ∀ σ ∈ S, Saving X B g Q (σ ∘ T)) :
    Model X B g H ρ Q (j ∘ T) := by
  refine ⟨(height_bound j T (Set.finite_range _)).trans ht, fun σ => hall (σ.comp j),
    count j S hρ fun σ h => ?_⟩
  obtain ⟨U, hU, h'⟩ := hs _ h
  exact ⟨U, hU, h'.close⟩

public theorem EIDiagonal.assemblyStep (hd : Diagonal) : EIDiagonal := by
  intro J P D ρ hJ hP hL hρ
  let s n := J n ^ (1 / 10^8 : ℝ)
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 10^8)).comp hJ
  filter_upwards [hd P s D ρ hP hs hρ, hJ.eventually_ge_atTop 1, hL 1] with n hn h1 h2
  have h : s n ≤ Real.logb 2 (P n) := le_trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) h2
  intro L s' g H Q H₀ B X hx K _ _ T hi ht hall S hc hs
  let j := (IsAlgClosed.lift (M := qbar) (S := K) (R := ℚ)).toRingHom
  exact hn h X hx _ (model j ht hall S hc hs) (hi.congruent j)

public theorem EPArch.assemblyStep (ha : Archimedean) : EPArch := by
  intro J P g D hJ hP hg
  filter_upwards [ha J P g D hJ hP hg] with n hn
  intro B hb X hx K _ _ T H Q hp ht hall hi S ρ hρ hq hs
  let j := (IsAlgClosed.lift (M := qbar) (S := K) (R := ℚ)).toRingHom
  refine hn hb H ρ Q hp hρ hq X hx (j ∘ T) ?_ ?_
  · choose f hf hsaving using
      fun v : ↥S => hs v.val v.prop
    have inj : Function.Injective f := by
      intro v w e
      exact Subtype.ext ((hf v).symm.trans ((congrArg InfinitePlace.mk e).trans (hf w)))
    apply model j ht hall (S.attach.map ⟨f, inj⟩)
    · rw [Finset.card_map, Finset.card_attach, div_mul_eq_mul_div,
        total_mul S Place.inf, div_le_iff₀ (by norm_num)]
      calc
        _ ≤ ∑ _v ∈ S, (2 : ℝ) := by
          gcongr
          rw [Place.deg_inf, InfinitePlace.mult]
          split <;> norm_num
        _ = _ := by simp
    · intro σ hσ
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hσ
      exact hsaving v
  · rcases hi with h | ⟨H₀, h₀, h⟩
    · exact .inl (h.direct j)
    · exact .inr ⟨H₀, h₀, h.congruent j⟩

/-! ## Parameter spaces: functoriality -/

namespace Parameter
open MvPolynomial

variable {k L : Type} [Field k] [Field L] {C : Parameter k}

private lemma Realizes.map {M : Type} [Field M] {σ : k →+* L} {θ : Fin C.n → L}
    (h : C.Realizes σ θ) (f : L →+* M) : C.Realizes (f.comp σ) (f ∘ θ) := by
  obtain ⟨a, b, hF, hd, rfl⟩ := h
  refine ⟨f ∘ a, f b, ?_, ?_, funext fun i => ?_⟩
  · have e : eval₂Hom (f.comp σ) (f ∘ a) = f.comp (eval₂Hom σ a) :=
      RingHom.ext fun _ => (map_eval₂Hom ..).symm
    rw [Sheet, e, ← Polynomial.map_map]
    exact Polynomial.IsRoot.map hF
  · rw [← eval₂_comp_left]
    exact (map_ne_zero f).mpr hd
  · rw [Function.comp_apply, point, point, eval₂_comp_left]
    congr 1
    funext i
    cases i with
    | inl => rfl
    | inr i =>
      fin_cases i
      · rfl
      · simp [eval₂_comp_left]

private lemma viaGeneric : ViaGeneric := by
  intro k _ C R _ _ u x j h L _ σ inj
  let f : FractionRing R →+* L := IsFractionRing.lift inj
  have h' := h.map f
  have e : f.comp j = σ := RingHom.ext (IsFractionRing.lift_algebraMap inj)
  change C.Realizes ((f.comp j).comp u) (f.comp j ∘ x) at h'
  rwa [e] at h'

variable (C) (j₀ : k →+* qbar) (σ : qbar →+* L) (a : Fin C.base → L) (b : L)

private abbrev chart : Chart where
  base := C.base
  n := C.n
  F := C.F.map (map j₀)
  monic := C.monic.map _
  d := map j₀ C.d
  coords i := map j₀ (C.coords i)

private lemma chart_d :
    eval₂ σ a (C.chart j₀).d = eval₂ (σ.comp j₀) a C.d :=
  eval₂_map ..

private lemma chart_point :
    (C.chart j₀).Point σ a b ↔
    C.Sheet (σ.comp j₀) a b ∧ eval₂ (σ.comp j₀) a C.d ≠ 0 := by
  have e : (eval₂Hom σ a).comp (map j₀) = eval₂Hom (σ.comp j₀) a :=
    RingHom.ext fun _ => eval₂_map ..
  rw [Sheet, ← e, ← Polynomial.map_map, Chart.Point, chart_d]
  rfl

private lemma chart_values :
    (C.chart j₀).values σ a b = C.point (σ.comp j₀) a b := by
  funext i
  simp only [Chart.values, Chart.inputs, point, chart, eval₂_map]

omit [NumberField K] in
private lemma chart_tensor (j : K →+* qbar) (G : I → MvPolynomial (Fin C.n) K) :
    (C.chart j₀).tensor σ a b (map j ∘ G) =
      eval₂ (σ.comp j) (C.point (σ.comp j₀) a b) ∘ G := by
  funext i
  rw [Chart.tensor, Function.comp_apply, Function.comp_apply, chart_values]
  exact eval₂_map ..

/-! ## Uniform domains over all complex embeddings -/

private def Budgets (R δ : ℝ) : Prop :=
  ∀ τ E, E ⊆ C.domain τ → volume (C.domain τ) / 2 ≤ volume E →
    δ ≤ volume.real E ∧ ∀ x ∈ E, ‖x‖ ≤ R

private lemma budgets [NumberField k] : ∃ R δ, 0 < δ ∧ C.Budgets R δ := by
  have hK τ : IsCompact (C.domain τ) := by
    unfold domain
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      isCompact_pi_infinite fun i => isCompact_closedBall (C.center τ i) (C.radius τ i)
  have hpos τ : 0 < volume (C.domain τ) := by
    refine volume.measure_pos_of_mem_nhds (x := C.center τ) ?_
    refine (eventually_all.mpr fun i => ?_)
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      (continuous_apply i).continuousAt.eventually
        (eventually_mem_set.mpr (Metric.closedBall_mem_nhds (C.center τ i) (C.pos τ i)))
  obtain ⟨R,hR⟩ := (isCompact_iUnion hK).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨τ₀,-,h₀⟩ := (Set.univ : Set (k →+* ℂ)).exists_min_image
    (fun τ => volume (C.domain τ)) (Set.toFinite _) Set.univ_nonempty
  refine ⟨R, (volume (C.domain τ₀) / 2).toReal, ?_, ?_⟩
  · refine ENNReal.toReal_pos ?_ ?_
    · exact (ENNReal.div_pos (hpos τ₀).ne' (by simp)).ne'
    · have := (hK τ₀).measure_lt_top (μ := volume)
      finiteness
  · intro τ E hE hm
    refine ⟨?_, fun x hx => hR x (Set.mem_iUnion.mpr ⟨τ,hE hx⟩)⟩
    refine ENNReal.toReal_mono ((measure_mono hE).trans_lt (hK τ).measure_lt_top).ne ?_
    exact (ENNReal.div_le_div_right (h₀ τ trivial) _).trans hm

/-! ## Through finite places -/

variable {p : ℕ} [Fact p.Prime] {R δ A' : ℝ}
  {u : k →+* K}

private lemma finiteSavings
    (hr : C.Budgets R δ) (hA : A ≤ A')
    (S : Finset (PPlace K p)) (hsize : B⁻¹ ≤ ∑ v ∈ S, v.place.weight)
    (hs : ∀ v ∈ S, C.BothAt u X T P Q B g A' v)
    (j : K →+* qbar) :
    FiniteSavings p (C.chart (j.comp u)) R δ X B g P Q A (j ∘ T) := by
  refine count j {ι : K →+* ℂ_[p] | PPlace.ofHom p ι ∈ S} ?_ ?_
  · -- Weight counts all embeddings above S
    refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
    rw [total_mul, ← Finset.sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [PPlace.deg_place, ← PPlace.card_fiber v ℂ_[p], Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  intro σ hσ
  let v := PPlace.ofHom p (σ.comp j)
  obtain ⟨G, hd, hsz, hloc, hsheet⟩ := hs v (Finset.mem_filter.mp hσ).2
  refine ⟨map j ∘ G, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Degree
    intro i
    simpa only [Function.comp_apply, totalDegree, support_map_of_injective _ j.injective]
      using hd i
  · -- Coefficients
    simp only [Function.comp_apply, coeff_map]
    refine (height_bound j (fun i : X.Index × (Fin C.n →₀ ℕ) => (G i.1).coeff i.2) ?_).trans hsz
    refine (Set.finite_iUnion fun i => (AddMonoidAlgebra.coeff (G i)).finite_range).subset ?_
    rintro _ ⟨⟨i,d⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,d,rfl⟩
  · -- Complex approximations
    intro τ
    obtain ⟨E, hsub, hm, hvol, he⟩ := hsheet (τ.comp j)
    obtain ⟨hδ, hR⟩ := hr _ E hsub hvol
    obtain ⟨E', hsub', hm', he'⟩ := hm.exists_measurable_subset_ae_eq
    refine ⟨E', hm', ?_, fun a ha => ?_⟩
    · rwa [measureReal_def, measure_congr he']
    obtain ⟨hd', hsaving⟩ := he a (hsub' ha)
    rw [chart_d]
    refine ⟨hR a (hsub' ha), hd', fun b hb => ?_⟩
    obtain ⟨U, hU, h'⟩ := hsaving b (((chart_point ..).mp hb).1)
    rw [chart_tensor]
    exact ⟨U, hU, fun i => (h'.close i).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hA))⟩
  · -- Local approximation
    obtain ⟨θ, hθ, hc⟩ := hloc
    let f := (v.extension (σ.comp j) rfl).toRingHom
    have nf x : ‖f x‖ = ‖x‖ := v.norm_algHom _ x
    let i := algebraMap K v.place.Completion
    have hf : f.comp i = σ.comp j := RingHom.ext (v.extension_apply _ rfl)
    have hθ' : C.Realizes ((σ.comp j).comp u) (f ∘ θ) := by
      rw [← hf]
      exact hθ.map f
    obtain ⟨a, b, hb, ha, e⟩ := hθ'
    refine ⟨a, b, (chart_point ..).mpr ⟨hb, ha⟩, ?_⟩
    rw [chart_tensor]
    intro d
    change ‖(σ.comp j) (T d) - eval₂ (σ.comp j)
      (C.point ((σ.comp j).comp u) a b) (G d)‖ ≤ _
    rw [← e, ← hf, ← eval₂_comp_left, RingHom.comp_apply, ← map_sub, nf]
    exact hc d

end Parameter

public theorem EPFinite.assemblyStep (hf : FinitePrime) : EPFinite := by
  refine ⟨Parameter.viaGeneric, ?_⟩
  intro p hp k _ _ C J P Q g D hJ hP hg hQ
  let : Fact p.Prime := ⟨hp⟩
  let j₀ := (IsAlgClosed.lift (M := qbar) (S := k) (R := ℚ)).toRingHom
  obtain ⟨R, δ, hδ, hr⟩ := C.budgets
  filter_upwards [eventually_ge_atTop (((10^4 * (D+1) : ℕ) : ℝ))] with c hc
  filter_upwards [hf p (C.chart j₀) R δ hδ J P g Q D hJ hP hg hQ, hP 0, hQ 0,
    hJ.eventually_ge_atTop 1] with n hn hpn hqn hjn
  intro B hb X hx K _ _ u T ht hi S hsize hs
  rw [pow_zero] at hpn hqn
  rw [le_div_iff₀ (zero_lt_one.trans_le hpn), one_mul] at hqn
  have hA := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hjn hc)
    ((zero_le_one.trans hpn).trans hqn)
  rw [Real.rpow_natCast] at hA
  obtain ⟨j, hj⟩ := Emb.exists_comp_eq u j₀
  exact hn hb X hx (j ∘ T) ((height_bound j T (Set.finite_range _)).trans ht)
    (hi.direct j) (hj ▸ C.finiteSavings hr hA S hsize hs j)

end OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing
