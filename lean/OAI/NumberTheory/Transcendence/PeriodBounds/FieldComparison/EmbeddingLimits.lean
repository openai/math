module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FieldExhaustion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.EmbeddingTopology
import OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Arith.Local.Place
import OAI.NumberTheory.Transcendence.Shared.DenseNF
import Mathlib.Analysis.Complex.IsIntegral

/-!
## Embeddings and exact-price limits in an exhaustion

Related arguments (especially `approximate`) in OAI.NumberTheory.Transcendence.PadicSchanuel.Coin.Joint:
matching the field embeddings at each index yields a model in which
each completed coefficient has representatives. The archimedean precursor
OAI.NumberTheory.Transcendence.Schanuel.Places.Seed has compactness for tight conic profiles,
the key to the exact-price limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

open Sight

/-- A choice of exhaustion and limit. -/
structure SweepEstimates where
  F : Fields
  ex : Exhausts F
  U : Ultrafilter ℕ
  free : (U : Filter ℕ) ≤ atTop

def Fields.inc (F : Fields) (n : ℕ) : F.K n →+* qbar :=
  (F.K n).val.toRingHom

namespace SweepEstimates

variable (r : SweepEstimates)

abbrev Slot (v : RPlace) (n : ℕ) := r.F.K n →+* completedAt v

variable {v : RPlace} {X : Type} [Finite X]

lemma rep (x : X → qbar) :
    ∀ᶠ n in r.U, r.F.inc n ∘ r.F.rep n ∘ x = x := by
  classical
  filter_upwards [r.free (eventually_all.mpr (fun i => r.ex (x i)))] with n hn
  funext i
  simp only [Function.comp_apply, Fields.rep, dite_eq_left (hn i)]
  rfl

lemma rep_ne {x : X → qbar} (hx : x ≠ 0) :
    ∀ᶠ n in r.U, r.F.rep n ∘ x ≠ 0 := by
  filter_upwards [r.rep x] with n h hn
  exact hx (by rw [← h, hn]; simp)

def lift {n} (σ : r.Slot v n) : Air v :=
  (Emb.exists_comp_eq (r.F.inc n) σ).choose

lemma lift_spec {n} (σ : r.Slot v n) : (r.lift σ).comp (r.F.inc n) = σ :=
  (Emb.exists_comp_eq (r.F.inc n) σ).choose_spec

def limit (σ : ∀ n, r.Slot v n) : Air v :=
  (r.U.map (fun n => r.lift (σ n))).lim

lemma tendsto_lift (σ : ∀ n, r.Slot v n) :
    Tendsto (fun n => r.lift (σ n)) r.U (𝓝 (r.limit σ)) :=
  (r.U.map _).le_nhds_lim

lemma fixed (σ : ∀ n, r.Slot v n) (x : X → qbar) :
    ∀ᶠ n in r.U, σ n ∘ r.F.rep n ∘ x = r.limit σ ∘ x := by
  filter_upwards [r.rep x,
    (r.tendsto_lift σ).eventually (stable v x _)] with n h e
  simpa only [r.lift_spec] using
    (show ((r.lift (σ n)).comp (r.F.inc n)) ∘ r.F.rep n ∘ x = _
      from (congrArg (fun y => r.lift (σ n) ∘ y) h).trans e)

lemma fixed_one (σ : ∀ n, r.Slot v n) (x : qbar) :
    ∀ᶠ n in r.U, σ n (r.F.rep n x) = r.limit σ x :=
  (r.fixed σ (fun _ : Unit => x)).mono fun _ e => congrFun e ()

lemma tendsto_return (τ : Air v) :
    Tendsto (fun n => r.lift (τ.comp (r.F.inc n))) atTop (𝓝 τ) := by
  refine (point_emb v).tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun x =>
    tendsto_const_nhds.congr' ?_)
  filter_upwards [r.ex x] with n hx
  exact (RingHom.congr_fun (r.lift_spec (τ.comp (r.F.inc n))) ⟨x,hx⟩).symm

open scoped BigOperators

/-- Any lifts of the stage embeddings give convergence of averages. -/
lemma average {f : Air v → ℝ} (hf : Continuous f) :
    Tendsto (fun n => 𝔼 σ : r.Slot v n, f (r.lift σ)) r.U
      (𝓝 (∫ τ, f τ ∂(sky qbar v))) := by
  have step n : Measurable (fun σ : r.Slot v n => f (r.lift σ)) := measurable_of_finite _
  have avg n : (𝔼 σ : r.Slot v n, f (r.lift σ)) =
      ∫ τ : Air v, f (r.lift (τ.comp (r.F.inc n))) ∂(sky qbar v) := by
    rw [← integral_sky, ← (sky_pull v (r.F.inc n)).map_eq]
    exact integral_map (meas_pull _).aemeasurable (step n).aestronglyMeasurable
  simp only [avg]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((step n).comp (meas_pull (r.F.inc n))).aestronglyMeasurable)
    (integrable_const C) (fun _ => .of_forall fun τ => hC _ trivial)
    (.of_forall fun τ => (hf.tendsto τ).comp (r.tendsto_return τ))).mono_left r.free

open scoped Arith.Often in
lemma dense (τ : Air v) : DenseRange τ := by
  cases v
  · obtain ⟨e,he⟩ := drops_equivalence τ
    obtain ⟨g,h⟩ := (show Function.Surjective (drops τ) from he ▸ e.surjective)
      qbar.val.toRingHom
    exact Dense.mono (fun x hx => ⟨g ⟨x,hx⟩, RingHom.congr_fun h ⟨x,hx⟩⟩)
      (dense_of_I_mem (K := qbar) (Complex.isIntegral_I ℚ))
  · exact Local.denseRange_qbar_cp τ

/-- Lift any completed coefficient along any sequence of slots
(cf. the p-adic Schanuel approximation by nearest point on a finite set). -/
lemma approximate (σ : ∀ n, r.Slot v n) (a : completedAt v) :
    ∃ y : ∀ n, r.F.K n, Tendsto (fun n => σ n (y n)) r.U (𝓝 a) := by
  have step n : ∃ y, ∀ z, dist (σ n y) a ≤ dist (σ n z) a + 1 / (n+1:ℝ) := by
    let S := Set.range fun y => dist (σ n y) a
    have hs : BddBelow S := ⟨0, by rintro _ ⟨y,rfl⟩; exact dist_nonneg⟩
    obtain ⟨_,⟨y,rfl⟩,h⟩ := exists_lt_of_csInf_lt (s := S) (Set.range_nonempty _)
      (lt_add_of_pos_right _ (by positivity : 0 < 1 / (n+1:ℝ)))
    exact ⟨y,fun z => h.le.trans (add_le_add (csInf_le hs ⟨z,rfl⟩) le_rfl)⟩
  choose y hy using step
  refine ⟨y,Metric.tendsto_nhds.mpr fun ε hp => ?_⟩
  obtain ⟨z,h⟩ := (dense (r.limit σ)).exists_dist_lt a (half_pos hp)
  rw [dist_comm] at h
  filter_upwards [r.fixed_one σ z,
    r.free (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hp)))]
    with n e p
  refine (hy n (r.F.rep n z)).trans_lt ?_
  rw [e]
  exact (add_lt_add h p).trans_eq (add_halves ε)

open OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

lemma bench (b : ∀ n, ConicProfile (r.F.K n)) :
    ∃ B, BenchLimit r.F r.U b B := by
  obtain ⟨z,hz,h⟩ := TightConic.compact r.U (w := fun n => (b n).z)
    fun n => ⟨(b n).tight,(b n).conic⟩
  let σ : ∀ n, r.Slot none n := fun n => (b n).incl
  refine ⟨⟨z,r.limit σ,hz.1,hz.2⟩, fun L x => (h.ice L _).congr' ?_⟩
  filter_upwards [r.fixed σ x] with n e
  exact congrArg _ e.symm

lemma cool [Nonempty X] {b : ∀ n, ConicProfile (r.F.K n)} {B}
    (h : BenchLimit r.F r.U b B) (L : Layout Plane X) (x : X → qbar) :
    Tendsto (fun n => (b n).ρ L (r.F.rep n ∘ x)) r.U (𝓝 (B.ρ L x)) := by
  by_cases hx : x = 0
  · subst x
    rw [ConicProfile.zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [r.rep (0:X → qbar)] with n e
    have hz : r.F.rep n ∘ (0:X → qbar) = 0 :=
      funext fun i => (r.F.inc n).injective (by rw [Pi.zero_apply,map_zero]; exact congrFun e i)
    rw [hz, ConicProfile.zero]
  · rw [← Real.exp_log (B.pos L hx)]
    exact ((Real.continuous_exp.tendsto _).comp (h L x)).congr' ((r.rep_ne hx).mono fun n h =>
      Real.exp_log ((b n).pos L h))

lemma duo_ext {t} {d d' : Duo v t} (h : d.1 = d'.1)
    (e : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → qbar),
      d.2.log L (d.1 ∘ x) = d'.2.log L (d'.1 ∘ x)) :
    d = d' := by
  refine Prod.ext h (Warm.ext ?_)
  intro X _ _ L y
  rw [h] at e
  refine (DenseRange.piMap (ι:=X) (fun _ => dense d'.1)).induction_on y
    (isClosed_eq (Warm.continuous_ρ L continuous_const continuous_id)
      (Warm.continuous_ρ L continuous_const continuous_id)) fun x => ?_
  change d.2.ρ L (d'.1 ∘ x) = d'.2.ρ L (d'.1 ∘ x)
  by_cases hz : d'.1 ∘ x = 0
  · rw [hz,Warm.zero,Warm.zero]
  exact Real.log_injOn_pos (d.2.pos L hz) (d'.2.pos L hz) (e _ _)

variable {t : ℝ} {b : ∀ n, ConicProfile (r.F.K n)} {B : ConicProfile qbar}

-- Compare OAI.NumberTheory.Transcendence.Schanuel.Places.Seed friendly_limit
lemma arch (cooling : BenchLimit r.F r.U b B)
    (σ : ∀ n, r.Slot none n) (P : ∀ _ : ℕ, Thermal t) :
    ∃ Q : Thermal t,
      (∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → qbar),
        Tendsto (fun n => (P n).log L (σ n ∘ r.F.rep n ∘ x)) r.U
          (𝓝 (Q.log L (r.limit σ ∘ x)))) ∧
      ((∀ n, PriceBounds (b n) none (σ n) (P n)) → PriceBounds B none (r.limit σ) Q) := by
  let Q := (r.U.map P).lim
  have l : Tendsto P r.U (𝓝 Q) := (r.U.map P).le_nhds_lim
  refine ⟨Q, fun L x => ?_,fun h => ?_⟩
  · refine (((Thermal.continuous_log t L _).tendsto Q).comp l).congr' ?_
    exact (r.fixed σ x).mono fun n e => congrArg ((P n).log L) e.symm
  have s {X} [Finite X] [Nonempty X] (L : Layout Plane X) y :
      Tendsto (fun n => Warm.ρ (v := none) (P n) L y) r.U
        (𝓝 (Warm.ρ (v := none) Q L y)) :=
    ((Warm.continuous_ρ (v := none) (t := t) L continuous_id
      (continuous_const (y:=y))).tendsto Q).comp l
  constructor
  · intro X _ _ L x
    refine le_of_tendsto_of_tendsto (s L _) ((r.cool cooling _ _).mul_const _) ?_
    filter_upwards [r.fixed σ x] with n e
    rw [← e]
    exact (h n).upper ..
  · intro X Y _ _ _ _ LX LY M y
    refine le_of_tendsto_of_tendsto (s LX _) (((r.cool cooling _ _).mul_const _).mul (s LY y)) ?_
    filter_upwards [r.fixed σ (vec M)] with n e
    rw [← show (M.map (r.F.rep n)).map (σ n) = M.map (r.limit σ)
      from Matrix.ext fun _ _ => congrFun e (_,_)]
    exact (h n).kernel ..

-- Adapted from OAI.NumberTheory.Transcendence.PadicSchanuel.Coin.Joint clearing_house.
lemma frost (cooling : BenchLimit r.F r.U b B)
    (p : Nat.Primes) (σ : ∀ n, r.Slot (some p) n) :
    letI : ∀ n, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue (r.F.K n) := fun n => coldNorm p (σ n)
    ∀ P : ∀ n, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice (r.F.K n) t,
      ∃ Q : Warm (some p) t,
        (∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → qbar),
          Tendsto (fun n => (P n).log L (r.F.rep n ∘ x)) r.U
            (𝓝 (Q.log L (r.limit σ ∘ x)))) ∧
        ((∀ (n) {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x),
          (P n).ρ L x ≤ (b n).ρ L x * OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm x ^ t) → PriceBounds B (some p) (r.limit σ) Q) := by
  let : ∀ n, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue (r.F.K n) := fun n => coldNorm p (σ n)
  intro P
  let m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel ℂ_[p.val] (fun n => r.F.K n) r.U := {
    R a x := Tendsto (fun n => σ n (x n)) r.U (𝓝 a)
    total := r.approximate σ
    zero := by simp
    one := by simp
    neg h := by simpa using h.neg
    add h g := by simpa using h.add g
    mul h g := by simpa using h.mul g
    norm h := h.norm }
  have read {X : Type} (x : X → qbar) :
      m.Vec (r.limit σ ∘ x) (fun n => r.F.rep n ∘ x) :=
    fun j => tendsto_const_nhds.congr' ((r.fixed_one σ (x j)).mono fun _ e => e.symm)
  refine ⟨m.price P, fun L x => ?_,fun h => ?_⟩
  · by_cases hx : r.limit σ ∘ x = 0
    · rw [hx,Warm.log,Warm.zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [r.fixed σ x] with n e
      have e' : r.F.rep n ∘ x = 0 :=
        funext fun i => (σ n).injective ((congrFun (e.trans hx) i).trans (map_zero _).symm)
      rw [e', OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log,OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.zero]
    exact (m.price_lim P L (read x)).log ((m.price P).pos L hx).ne'
  have up {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
      (m.price P).ρ L (r.limit σ ∘ x) ≤ B.ρ L x * OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm (r.limit σ ∘ x) ^ t := by
    by_cases hx : r.limit σ ∘ x = 0
    · rw [hx,OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.zero]
      exact mul_nonneg (B.nn ..) (Real.rpow_nonneg (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg _) _)
    exact le_of_tendsto_of_tendsto' (m.price_lim P L (read x))
      ((r.cool cooling L x).mul ((m.eu (read x)).rpow_const (Or.inl (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_pos hx).ne')))
      (fun n => h n L _)
  exact ⟨fun L x => up L x, fun LX LY M y =>
    ((m.price P).contract LX LY _ y).trans
      (mul_le_mul_of_nonneg_right (up _ (vec M)) ((m.price P).nonneg ..))⟩

end SweepEstimates

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
