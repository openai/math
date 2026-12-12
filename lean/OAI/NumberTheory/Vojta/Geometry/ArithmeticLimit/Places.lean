module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.MeasureTheory.WeakLimit

/-!
# Ultralimit distributions on places
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} (u : Ultrafilter ι) (α : ι → Type)

/-- Probability mean of finitely supported weights. -/
structure Weights (X : Type) where
  val : X → ℝ
  fin : Function.HasFiniteSupport val
  nn : ∀ x, 0 ≤ val x
  total : ∑ᶠ x, val x = 1

/-- Space of ultralimits supporting the probability. -/
abbrev Spot := {v : Ultrafilter (Σ i, α i) // v.map Sigma.fst = u}

variable {u α}

lemma Spot.tendsto_fst (v : Spot u α) : Tendsto (Sigma.fst (β := α)) v.val u :=
  le_of_eq (congrArg (fun w : Ultrafilter ι ↦ (w : Filter ι)) v.prop)

private lemma map_cont {X Y : Type} (f : X → Y) : Continuous (Ultrafilter.map f) := by
  refine (continuous_ultrafilter_extend (pure ∘ f)).congr fun v ↦ ?_
  exact ultrafilter_extend_eq_iff.mpr ((v.map f).tendsto_pure_self.comp tendsto_map)

local instance : CompactSpace (Spot u α) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (map_cont _) continuous_const).isCompact

open OAI.MeasureTheory

private lemma Weights.mul_fin {X : Type} (w : Weights X) (f : X → ℝ) :
    Function.HasFiniteSupport (fun x ↦ w.val x * f x) :=
  w.fin.subset (Function.support_mul_subset_left ..)

private def Weights.stage {X : Type} [TopologicalSpace X] (w : Weights X) : WeakLimit.Stage X where
  mean :=
   { toFun := fun f ↦ ∑ᶠ x, w.val x * f x
     map_add' := fun f g ↦ by
       rw [← finsum_add_distrib (w.mul_fin f) (w.mul_fin g)]
       exact finsum_congr fun x ↦ mul_add ..
     map_smul' := fun r f ↦ by
       change (∑ᶠ x, w.val x * (r * f x)) = r * _
       rw [mul_finsum]
       exact finsum_congr fun x ↦ mul_left_comm .. }
  const c := by
    change ∑ᶠ x, w.val x * c = _
    rw [← finsum_mul, w.total, one_mul]
  good := Set.univ
  upper f := by
    let y := ∑ᶠ x, w.val x * f x
    change ∃ x ∈ Set.univ, y ≤ f x
    by_contra! h
    have : 0 < ∑ᶠ x, w.val x * (y - f x) := by
      have : ∃ x, 0 < w.val x := by
        by_contra! h'
        have := w.total
        simp_rw [show ∀ x, w.val x = 0 from fun x ↦ (h' x).antisymm (w.nn x)] at this
        simp at this
      exact finsum_pos (fun x ↦ mul_nonneg (w.nn x) (sub_nonneg.mpr (h x trivial).le))
        (this.imp fun x hx ↦ mul_pos hx (sub_pos.mpr (h x trivial))) (w.mul_fin _)
    simp only [mul_sub] at this
    rw [finsum_sub_distrib (w.mul_fin _) (w.mul_fin _), ← finsum_mul, w.total, one_mul] at this
    exact lt_irrefl y (sub_pos.mp this)

private lemma exists_continuous_limit (f : (Σ i, α i) → ℝ) (C : ℝ)
    (h : ∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) :
    ∃ g : C(Spot u α, ℝ), ∀ v : Spot u α, Tendsto f v.val (𝓝 (g v)) := by
  let X := Icc (-|C|) |C|
  let f' : _ → X := fun a ↦ ⟨max (-|C|) (min |C| (f a)), le_max_left ..,
    max_le ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)) (min_le_left ..)⟩
  let g : C(Spot u α, ℝ) := ⟨fun v ↦ (Ultrafilter.extend f' v.val).val,
    continuous_subtype_val.comp ((continuous_ultrafilter_extend f').comp continuous_subtype_val)⟩
  refine ⟨g, fun v ↦ ((continuous_subtype_val.tendsto _).comp
    (show Tendsto f' v.val (𝓝 (Ultrafilter.extend f' v.val)) from
      ultrafilter_extend_eq_iff.mp rfl)).congr' ?_⟩
  filter_upwards [v.tendsto_fst.eventually h] with a ha
  have ⟨h1, h2⟩ := abs_le.mp ((ha a.snd).trans (le_abs_self C))
  change max _ (min _ (f a)) = f a
  rw [min_eq_right h2, max_eq_right h1]

theorem exists_spot_measure [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (w : ∀ i, Weights (α i)) :
    ∃ μ : Measure (Spot u α), IsProbabilityMeasure μ ∧
      ∀ (f : (Σ i, α i) → ℝ) (C : ℝ), (∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) →
      ∃ g : Spot u α → ℝ, Continuous g ∧ Integrable g μ ∧
        (∀ v : Spot u α, Tendsto f v.val (𝓝 (g v))) ∧
        Tendsto (fun i ↦ ∑ᶠ x, (w i).val x * f ⟨i, x⟩) u (𝓝 (∫ v, g v ∂μ)) := by
  let : ∀ i, TopologicalSpace (α i) := fun _ ↦ ⊥
  let : ∀ i, DiscreteTopology (α i) := fun _ ↦ ⟨rfl⟩
  let L : (∀ i, α i) → Spot u α := fun x ↦ ⟨u.map fun i ↦ ⟨i, x i⟩,
    (Ultrafilter.map_map ..).trans (Ultrafilter.map_id _)⟩
  obtain ⟨μ, hμ, ht, -⟩ := WeakLimit.exists_measure (fun i ↦ (w i).stage) u L isClosed_univ (by simp)
  refine ⟨μ, hμ, fun f C h ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_continuous_limit f C h
  refine ⟨g, g.continuous, ?_, hg, ?_⟩
  · refine (integrable_const C).mono' g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    exact le_of_tendsto (hg v).norm ((v.tendsto_fst.eventually h).mono fun a ha ↦ ha a.snd)
  exact ht g (fun i ↦ ⟨fun x ↦ f ⟨i, x⟩, continuous_of_discreteTopology⟩)
    (fun x ↦ (hg (L x)).comp tendsto_map)

private def Weights.mix {X : Type} (p q : Weights X) : Weights X where
  val x := (p.val x + q.val x) / 2
  fin := (p.fin.union q.fin).subset (by
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, Set.mem_union, ne_eq, not_not, not_or] at *
    simp [hx])
  nn x := div_nonneg (add_nonneg (p.nn x) (q.nn x)) (by norm_num)
  total := by
    simp only [div_eq_mul_inv, ← finsum_mul, finsum_add_distrib p.fin q.fin, p.total, q.total]
    norm_num

private lemma Weights.exists_mix {X : Type} (p : ℕ → Weights X) (n : ℕ) :
    ∃ q : Weights X, ∀ m < n, ∀ x, (p m).val x ≤ 2 ^ (m+1) * q.val x := by
  induction n generalizing p with
  | zero => exact ⟨p 0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (fun i ↦ p (i+1))
    refine ⟨(p 0).mix q, fun m hm x ↦ ?_⟩
    cases m with
    | zero => simp only [mix, zero_add, pow_one]; linarith [q.nn x]
    | succ m =>
      refine (hq m (by omega) x).trans ?_
      rw [pow_succ _ (m+1), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mix]
      linarith [(p 0).nn x]

private lemma Weights.exists_normalize {X : Type} [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : Function.HasFiniteSupport f) :
    ∃ p : Weights X, ∀ x, f x = (∑ᶠ y, f y) * p.val x := by
  classical
  by_cases h : ∃ x, 0 < f x
  · let t := ∑ᶠ y, f y
    have ht : 0 < t := finsum_pos hf h hf'
    refine ⟨⟨fun x ↦ f x * t⁻¹, hf'.subset (Function.support_mul_subset_left ..),
      fun x ↦ mul_nonneg (hf x) (by positivity), ?_⟩, ?_⟩
    · rw [← finsum_mul, mul_inv_cancel₀ ht.ne']
    intro x
    change f x = t * (f x * t⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one]
  · have he : ∀ x, f x = 0 := fun x ↦ le_antisymm (le_of_not_gt (fun hx ↦ h ⟨x, hx⟩)) (hf x)
    let x := Classical.arbitrary X
    exact ⟨⟨fun y ↦ if y = x then 1 else 0,
      (Set.finite_singleton x).subset (by simp [Set.subset_def]), fun y ↦ by split <;> norm_num,
      by rw [finsum_eq_single _ x (fun y hy ↦ ite_eq_right hy), ite_eq_left rfl]⟩, by simp [he]⟩


private lemma exists_density [∀ i, Nonempty (α i)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (w : ∀ i, Weights (α i)) (ρ : (Σ i, α i) → ℝ), (∀ z, 0 ≤ ρ z) ∧
      (∀ᶠ i in u, ∀ x, (w i).val x = b ⟨i, x⟩ * ρ ⟨i, x⟩ / h i) ∧
      ∀ j, Controlled u ρ (c j) := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  let f i j (x : α i) := b ⟨i, x⟩ * |c j ⟨i, x⟩|
  have fn i j x : 0 ≤ f i j x := mul_nonneg (pos _).le (abs_nonneg _)
  have ff i j : Function.HasFiniteSupport (f i j) :=
    (fin j i).subset fun x hx hz ↦ hx (by simp [f, hz])
  choose q hq using fun i j ↦ Weights.exists_normalize (f i j) (fn i j) (ff i j)
  choose w hw using fun i ↦ Weights.exists_mix (fun m ↦ q i (e m)) ⌊h i⌋₊
  let ρ (z : Σ i, α i) := |h z.fst| * (w z.fst).val z.snd / b z
  refine ⟨w, ρ, fun z ↦ div_nonneg (mul_nonneg (abs_nonneg _) ((w _).nn _)) (pos _).le, ?_, ?_⟩
  · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with i hi x
    simp only [ρ, mul_div_cancel₀ _ (pos ⟨i, x⟩).ne', abs_of_pos hi]
    field_simp
  intro j
  obtain ⟨m, rfl⟩ := he j
  obtain ⟨C, hC⟩ := bd (e m)
  refine ⟨2^(m+1) * |C|, by positivity, ?_⟩
  filter_upwards [hC, (tendsto_nat_floor_atTop.comp hlim).eventually
    (eventually_gt_atTop m)] with i hCi hi x
  apply (mul_le_mul_iff_right₀ (pos ⟨i, x⟩)).mp
  calc
    _ = _ := hq i (e m) x
    _ ≤ (|C| * |h i|) * (2^(m+1) * (w i).val x) := by
      exact mul_le_mul (hCi.trans (by rw [← abs_mul]; exact le_abs_self _))
        (hw i m hi x) ((q _ _).nn _) (by positivity)
    _ = _ := by
      simp only [ρ]
      field_simp [(pos ⟨i, x⟩).ne']

/-- Scale the places so every fixed test has bounded rescaled cost. Take a corresponding
probability measure, so expectation of rescaled costs matches the normalized total. -/
theorem exists_scaled_measure [∀ i, Nonempty (α i)]
    [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (ρ s : (Σ i, α i) → ℝ) (μ : Measure (Spot u α)), IsProbabilityMeasure μ ∧
      (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ s z) ∧ (∀ z, 0 < s z) ∧
      (∀ j, Controlled u ρ (c j)) ∧
      ∀ d, Controlled u ρ d →
        ∃ g : Spot u α → ℝ, Integrable g μ ∧
          (∀ v : Spot u α, Tendsto (fun z ↦ d z / s z) v.val (𝓝 (g v))) ∧
          Tendsto (fun i ↦ (∑ᶠ x, b ⟨i, x⟩ * d ⟨i, x⟩) / h i) u
            (𝓝 (∫ v, g v ∂μ)) := by
  obtain ⟨w, ρ, nρ, hw, ctrl⟩ := exists_density h hlim b pos c fin bd
  let s z := if 0 < ρ z then ρ z else 1
  have ge z : ρ z ≤ s z := by unfold s; split <;> linarith
  have gt z : 0 < s z := by unfold s; split <;> linarith
  obtain ⟨μ, hμ, ht⟩ := exists_spot_measure (u := u) w
  refine ⟨ρ, s, μ, hμ, nρ, ge, gt, ctrl, ?_⟩
  rintro d ⟨C, nC, hC⟩
  obtain ⟨g, -, hint, hlim, hglobal⟩ := ht (fun z ↦ d z / s z) C (by
    filter_upwards [hC] with i hi x
    rw [abs_div, abs_of_pos (gt _), div_le_iff₀ (gt _)]
    exact (hi x).trans (mul_le_mul_of_nonneg_left (ge _) nC))
  refine ⟨g, hint, hlim, hglobal.congr' ?_⟩
  filter_upwards [hC, hw] with i hi hm
  rw [div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun x ↦ ?_
  rw [hm]
  rcases (nρ ⟨i, x⟩).eq_or_lt with hz|hp
  · have hd := hi x
    rw [← hz, mul_zero, abs_nonpos_iff] at hd
    simp [hd]
  · rw [show s ⟨i, x⟩ = ρ ⟨i, x⟩ from ite_eq_left hp, div_eq_mul_inv]
    field_simp

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
