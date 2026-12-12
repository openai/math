module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.SimultaneousBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.ExpectedCost
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FieldUpperBound

/-!
## Archimedean cap

Heights via embedding expectations; sector estimates and archimedean
scored warm/cold price comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped ProbabilityTheory
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

variable {X : Type} [Fintype X] (T : X → K)

private lemma tests (v : RPlace) : (Set.range (shade T v)).Finite := by
  refine ((finite_draw (v := v) T).image (fun y => max (Real.log (size v y)) 0)).subset ?_
  rintro _ ⟨σ,rfl⟩
  exact ⟨_, Set.mem_range_self σ,rfl⟩

private lemma integrable (v : RPlace) : Integrable (shade T v) (sky K v) :=
  integrable_event _ (fun y => max (Real.log (size v y)) 0) measurable_id

private lemma often (v : RPlace) : Nonempty (K →+* completedAt v) :=
  (sky K v).nonempty_of_neZero

private lemma shade_le (v : RPlace) (σ : K →+* completedAt v) :
    shade T v σ ≤ ⨆ τ, shade T v τ :=
  le_ciSup (tests T v).bddAbove σ

private lemma heightAt_nonneg (v : RPlace) : 0 ≤ heightAt T v := by
  unfold heightAt
  split
  · obtain ⟨σ⟩ := often (K := K) v
    exact (le_max_right _ _).trans (shade_le T v σ)
  · exact integral_nonneg fun _ => le_max_right _ _

lemma height_nonneg : 0 ≤ height T := tsum_nonneg (heightAt_nonneg T)

private lemma stable {E : Type} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (ι : K →+* E) :
    height (ι ∘ T) = height T := by
  apply tsum_congr
  intro v
  unfold heightAt
  split
  · exact (Function.Surjective.iSup_comp (g := shade T v)
      (show Function.Surjective (fun σ : E →+* completedAt v => σ.comp ι) from
        fun τ => Emb.exists_comp_eq ι τ))
  · rw [← (sky_pull v ι).map_eq, integral_map (sky_pull v ι).measurable.aemeasurable]
    · rfl
    · exact (measurable_event _ (fun y => max (Real.log (size v y)) 0) measurable_id).aestronglyMeasurable

variable [Nonempty X]

private lemma finite_stature : (Function.support (heightAt T)).Finite := by
  change ∀ᶠ v in cofinite, heightAt T v = 0
  have h : ∀ᶠ v in cofinite, ∀ σ, shade T v σ = 0 := by
    by_cases ht : T = 0
    · subst T; exact .of_forall fun _ σ => by simp [shade, size_zero]
    · exact (eventually_size ht).mono fun _ h σ => by simp [shade,h]
  filter_upwards [h, eventually_cofinite_ne none] with v h hv
  simp [heightAt,hv,h]

private lemma summable : Summable (heightAt T) :=
  summable_of_hasFiniteSupport (finite_stature T)

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] [Nonempty X] in
private lemma masked (n : ℕ) (x : (Fin n → X) → K)
    (hx : ∀ i, x i = 0 ∨ x i = tpow T n i)
    (v : RPlace) (σ : K →+* completedAt v) :
    shade x v σ ≤ n * shade T v σ := by
  have hz := (show 0 ≤ shade T v σ from le_max_right _ _)
  refine max_le ?_ (by positivity)
  have le (i) : ‖(σ ∘ x) i‖ ≤ ‖tpow (σ ∘ T) n i‖ := by
    rcases hx i with h|h
    · rw [Function.comp_apply,h,map_zero,norm_zero]; exact norm_nonneg _
    · rw [Function.comp_apply,h]
      exact le_of_eq (congrArg _ (map_prod ..))
  have h : size v (σ ∘ x) ≤ size v (σ ∘ T) ^ n := by
    have he : size v (tpow (σ ∘ T) n) = _ := size_tpi v (fun _ => σ ∘ T)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
    rw [← he]
    by_cases hv : v = none
    · subst v; exact eu_mono le
    · rw [size_norm hv, size_norm hv]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (le i).trans (norm_le_pi_norm _ _)
  rcases (size_nonneg v (σ ∘ x)).eq_or_lt with e|e
  · rw [← e,Real.log_zero]; positivity
  refine (Real.log_le_log e h).trans ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

lemma stature : HeightSummation K T where
  finite := finite_stature T
  finite_tests := tests T
  integrable := SectorLimits.integrable T
  stable := stable T
  sector_bound n x hx := by
    unfold height
    rw [← tsum_mul_left]
    refine (summable x).tsum_le_tsum (fun v => ?_) ((summable T).mul_left _)
    unfold heightAt
    split
    · have := often (K := K) v
      exact ciSup_le fun σ => (masked T n x hx v σ).trans
        (mul_le_mul_of_nonneg_left (shade_le T v σ) (by positivity))
    · rw [← integral_const_mul]
      exact integral_mono (integrable x v) ((integrable T v).const_mul _) (masked T n x hx v)

private lemma top_cap (σ : ArchEmbedding K) :
    Real.log (size none (σ ∘ T)) ≤ height T := by
  refine le_trans ?_ ((summable T).le_tsum none (fun v _ => heightAt_nonneg T v))
  rw [heightAt, ite_eq_left rfl]
  exact le_trans (le_max_left _ _) (shade_le T none σ)

variable (D : Roof K S)

private lemma low (L : Layout Plane X) (hne : T ≠ 0) (t : PositiveTemperature) :
    D.bench.log L T - t.val * height T ≤
      (D.sheet _ t.2).mean none (has_arch D) L T := by
  have h := Sheet.Bridge.partial_sum (D.bridge _ t.2) L hne {none}
    (by simpa using has_arch D) (by simp)
  simp only [show ({none} : Finset RPlace).attach = {⟨none, by simp⟩} by rfl,
    Finset.sum_singleton] at h
  rw [sub_le_iff_le_add]
  refine le_trans (by linarith only [h]) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((summable_tailFee_off T {none}).tsum_le_tsum
      (fun v => ?_) (summable T)) t.2.le))
  by_cases hv : v = none
  · rw [ite_eq_left (by simpa)]
    exact heightAt_nonneg T v
  rw [ite_eq_right (by simpa),heightAt,ite_eq_right hv]
  exact integral_mono (integrable_event T (fun y => Real.log (size v y)) measurable_id)
    (integrable T v) fun _ => le_max_left _ _

lemma unweighted (L : Layout Plane X) (n : ℕ)
    (x : (Fin n → X) → K) (hx : ∀ i, x i = 0 ∨ x i = tpow T n i) (hne : x ≠ 0)
    (t : PositiveTemperature) :
    D.bench.log (L.pow n) x - t.val * n * height T ≤
      (D.sheet _ t.2).mean none (has_arch D) (L.pow n) x := by
  rw [mul_assoc]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    ((stature T).sector_bound _ _ hx) t.2.le) _).trans (low x D _ hne t)

attribute [local instance] marg_prob

lemma ask_int (L : Layout Plane X) (s : X → ℝ) (t : PositiveTemperature) :
    Integrable (ask L T s t) (marg D t) :=
  integrable_draw (v := none) (t := t.val) (g := fun y P => P.log L (weigh t.val y s))
    T (fun y => Warm.continuous_log (v := none) (t := t.val) L (weigh t.val y s))
    measurable_fst measurable_snd

lemma prices (L : Layout Plane X) (hne : T ≠ 0) (s) (hs : IsScore L s) :
    Tracks D (price D L T s) (ask L T s) (height T) := by
  refine track _ _ _ (height_nonneg T) (fun t => ?_) (ask_int T D L s) (fun t z hz => ?_)
    (fun t => ?_)
  · exact measurable_draw (v := none) (t := t.val) (g := fun y P => P.log L (weigh t.val y s)) T
      (fun y => (Warm.continuous_log (v := none) (t := t.val) L (weigh t.val y s)).measurable) measurable_fst measurable_snd
  · refine (FlagTests.thermal_upper_field z.2 D.bench.z D.bench.incl z.1
      (fun M U => ?_) hs T).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (top_cap T z.1) t.2.le) _)
    exact (((D.sheet _ t.2).kind none (has_arch D) z.1).perks _ hz).upper _ _
  · have nz (σ : K →+* ℂ) : σ ∘ T ≠ 0 :=
      fun e => hne (funext fun i => σ.injective (by simpa using congrFun e i))
    rw [sub_le_iff_le_add,price,fee_le_iff_sector hs (nz D.bench.incl)]
    intro n hn q hq
    rw [← piece_map] at hq ⊢
    have hp : piece q T ≠ 0 := fun e => hq (by rw [e]; ext; simp)
    have low := unweighted T D L n (piece q T) (fun i => by
      simp only [piece, Pi.mul_apply, mask]
      split <;> simp) hp t
    change D.bench.log (L.pow n) (piece q T) + _ ≤ _
    have high : (D.sheet _ t.2).mean none (has_arch D) (L.pow n) (piece q T)
        + total s n (sample q) ≤ n * ∫ z, ask L T s t z ∂(marg D t) := by
      have i := integrable_log (μ := marg D t) (v := none) (t := t.val)
        (L.pow n) (piece q T) measurable_fst measurable_snd
      have h := integral_mono
        (i.add (integrable_const (total s n (sample q))))
        ((ask_int T D L s t).const_mul (n : ℝ))
      rw [integral_add' i (integrable_const _), integral_const_mul,
        integral_const,probReal_univ,one_smul] at h
      apply h
      intro z
      simp only [Pi.add_apply,piece_map]
      apply (thermal_log_le_iff z.2 hs (nz z.1)).mp le_rfl n hn q
      rw [← piece_map]
      exact fun e => hp (funext fun j => z.1.injective (by simpa using congrFun e j))
    linarith only [low, high]

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
