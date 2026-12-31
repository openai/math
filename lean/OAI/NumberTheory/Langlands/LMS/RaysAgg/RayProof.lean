module

public import OAI.NumberTheory.Langlands.LMS.RaysAgg.RayBasic
public import OAI.NumberTheory.Langlands.LMS.Tits
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of disintegration at infinity

Construct samples using countably many evaluations and pass through
asymptotic squared distances and charges by dominated convergence.
Compatibility with operations follows on slices or asymptotically.
In the latter case, compare global errors to local errors to get
almost sure agreement by a subsequence.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory _root_.Filter

open Topology

noncomputable section

namespace RaysAgg

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : LMS C} {L : Ω → LMS C}
  (d : Disintegration S μ L) (T : S.TitsSystem) (l : (i : Ω) → (L i).TitsSystem)
  {x y : T.space A} {f g : (i : Ω) → (l i).space A}

@[expose] def Sample (x : T.space A) (f : (i : Ω) → (l i).space A) : Prop :=
  ∀ n, d.Rel (travel T x (τ n)) (fun i => travel (l i) (f i) (τ n))

lemma has_sample (x : T.space A) : ∃ f, Sample d T l x f := by
  let p (n) := travel T x (τ n)
  have hc : ∀ᵐ i ∂μ, Compatible (fun n => d.rep (p n) i) := by
    unfold Compatible
    simp only [ae_all_iff]
    intro n m h
    exact ((d.rel_rep _).eq_iff ((d.rel_zero A).interp (d.rel_rep _) _)).mp
      (compatible T x n m h)
  let f (i) := Classical.epsilon fun z : (l i).space A =>
    ∀ n, travel (l i) z (τ n) = d.rep (p n) i
  exact ⟨f, fun n => hc.mono fun i hi => (Classical.epsilon_spec (realize (l i) hi) n).symm⟩

lemma of_represented
    (h : ∀ t, d.Represents (fun i => travel (l i) (f i) t)) : ∃ x, Sample d T l x f := by
  choose p hp using fun n => h (τ n)
  have hc : Compatible p := fun n m he =>
    ((hp n).eq_iff ((d.rel_zero A).interp (hp m) _)).mpr
      (.of_forall fun i => compatible (l i) (f i) n m he)
  obtain ⟨x, hx⟩ := realize T hc
  exact ⟨x, fun n => by rw [hx]; exact hp n⟩

variable {d T l}

lemma Sample.eval (hx : Sample d T l x f) (t : ℝ) :
    d.Rel (travel T x t) (fun i => travel (l i) (f i) t) := by
  obtain ⟨m, hm⟩ := (τ_tendsto.eventually (eventually_ge_atTop t)).exists
  simp_rw [travel_interp _ _ hm]
  exact (d.rel_zero A).interp (hx m) _

lemma Sample.congr (hx : Sample d T l x f) (h : ∀ᵐ i ∂μ, f i = g i) :
    Sample d T l x g :=
  fun n => (hx n).congr (h.mono fun i hi => congrArg (travel (l i) · (τ n)) hi)

lemma Sample.int_norm_sq (hx : Sample d T l x f) :
    Integrable (fun i => dist (f i) 0 ^ 2) μ := by
  have h := (hx 0).avg_dist_zero_sq.integrable
  simp_rw [travel_norm] at h
  simpa [τ] using h

omit [IsProbabilityMeasure μ] in
private lemma average_limit
    {a : ℕ → ℝ} {u : ℕ → Ω → ℝ} (h : ∀ n, Average μ (a n) (u n))
    {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
    {v : Ω → ℝ} (hv : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)))
    {g : Ω → ℝ} (hi : Integrable g μ) (hle : ∀ n i, ‖u n i‖ ≤ g i) :
    Average μ b v := by
  have hm n := (h n).integrable.1
  constructor
  · exact hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm (.of_forall hv))
      (.of_forall fun i => le_of_tendsto' (hv i).norm fun n => hle n i)
  · apply tendsto_nhds_unique
      (tendsto_integral_of_dominated_convergence _ hm hi
        (fun n => .of_forall (hle n)) (.of_forall hv))
    exact ha.congr (fun n => (h n).integral_eq.symm)

private lemma bound_dist (x y : T.space A) (n : ℕ) :
    ‖(dist (travel T x (τ n)) (travel T y (τ n)) / τ n) ^ 2‖ ≤
      2 * (dist x 0 ^ 2 + dist y 0 ^ 2) := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply le_trans _ (show (dist x 0 + dist y 0) ^ 2 ≤ _ from by
    nlinarith [sq_nonneg (dist x 0 - dist y 0)])
  apply pow_le_pow_left₀ (div_nonneg dist_nonneg (τ_pos n).le)
  rw [div_le_iff₀' (τ_pos n), mul_add, ← travel_norm, ← travel_norm]
  exact dist_triangle_right ..

lemma Sample.avg_dist_sq (hx : Sample d T l x f) (hy : Sample d T l y g) :
    Average μ (dist x y ^ 2) (fun i => dist (f i) (g i) ^ 2) := by
  have h n := ((hx n).avg_dist_sq (hy n)).div_const (τ n ^ 2)
  simp only [← div_pow] at h
  exact average_limit h ((tendsto_dist T x y).pow 2)
    (fun i => (tendsto_dist (l i) (f i) (g i)).pow 2)
    ((hx.int_norm_sq.add hy.int_norm_sq).const_mul 2)
    (fun n i => bound_dist (f i) (g i) n)

lemma Sample.unique (hf : Sample d T l x f) (hg : Sample d T l x g) :
    ∀ᵐ i ∂μ, f i = g i := by
  simpa using ((hf.avg_dist_sq hg).zero_iff (.of_forall fun _ => sq_nonneg _)).mp (by simp)

private lemma bound_pairing (x : T.space A) (y : S A) (n : ℕ) :
    ‖pairing (travel T x (τ n)) y / τ n‖ ≤ dist x 0 ^ 2 + dist y 0 ^ 2 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (τ_pos n)]
  apply le_trans _ (show dist x 0 * dist y 0 ≤ _ from by
    nlinarith [sq_nonneg (dist x 0 - dist y 0)])
  rw [div_le_iff₀' (τ_pos n), ← mul_assoc, ← travel_norm]
  exact abs_pairing_le ..

lemma Sample.avg_J (hx : Sample d T l x f) (y : S A) :
    Average μ (T.solar.J x y) (fun i => (l i).solar.J (f i) (d.rep y i)) :=
  average_limit (fun n => ((hx n).avg_pairing (d.rel_rep y)).div_const (τ n))
    (tendsto_charge T x y) (fun i => tendsto_charge (l i) ..)
    (hx.int_norm_sq.add (d.avg_dist_zero_sq y).integrable)
    (fun n i => bound_pairing (f i) (d.rep y i) n)

lemma sample_zero (A) : Sample d T l (0 : T.space A) (fun _ => 0) := by
  intro n
  simp_rw [travel_zero]
  exact d.rel_zero A

lemma Sample.shift (hx : Sample d T l x f) (r : ℝ) :
    Sample d T l (shift x r) (fun i => shift (f i) r) := by
  intro n
  simp_rw [travel_shift]
  exact (hx n).shift _

lemma Sample.act (hx : Sample d T l x f) (e : A.Iso B) :
    Sample d T l (T.space.act e x) (fun i => (l i).space.act e (f i)) := by
  intro n
  simp_rw [travel_act]
  exact (hx n).act _

variable {z : T.space B} {k : (i : Ω) → (l i).space B}

lemma Sample.sum (hx : Sample d T l x f) (hz : Sample d T l z k) (h : A.Same B) :
    Sample d T l (T.space.sum h x z) (fun i => (l i).space.sum h (f i) (k i)) := by
  intro n
  simp_rw [travel_sum]
  exact (hx n).sum (hz n) _

lemma Sample.mul (hx : Sample d T l x f) (hz : Sample d T l z k) :
    Sample d T l (T.space.mul x z) (fun i => (l i).space.mul (f i) (k i)) := by
  intro n
  simp_rw [travel_mul]
  exact (hx n).mul (hz n)

@[expose] def Near (x : T.space A) (p : ℕ → S A) : Prop :=
  Tendsto (fun n => dist (travel T x (τ n)) (p n) / τ n) atTop (𝓝 0)

lemma sample_near {p : ℕ → S A} {q : ℕ → ∀ i, L i A} (hp : ∀ n, d.Rel (p n) (q n))
    (hx : Near x p) (hf : ∀ᵐ i ∂μ, Near (f i) (fun n => q n i)) :
    Sample d T l x f := by
  obtain ⟨g, hg⟩ := has_sample d T l x
  have h n := ((hg n).avg_dist_sq (hp n)).div_const (τ n ^ 2)
  simp only [← div_pow] at h
  unfold Near at hx hf
  obtain ⟨m, hm, ht⟩ := Average.subseq_tendsto h
    (fun _ _ => sq_nonneg _) (by simpa using hx.pow 2)
  apply hg.congr
  filter_upwards [ht, hf] with i hi hi'
  have hz : Tendsto (fun n => dist (travel (l i) (g i) (τ (m n))) (q (m n) i) / τ (m n))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (div_nonneg dist_nonneg (τ_pos _).le), Real.sqrt_zero] using hi.sqrt
  rw [← dist_le_zero, ← zero_add (0 : ℝ)]
  apply le_of_tendsto_of_tendsto'
    ((tendsto_dist (l i) (g i) (f i)).comp hm.tendsto_atTop)
    (hz.add (hi'.comp hm.tendsto_atTop))
  intro n
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle_right ..) (τ_pos _).le

lemma near_sup (x y : T.space A) :
    Near (x ⊔ y) (fun n => travel T x (τ n) ⊔ travel T y (τ n)) := by
  unfold Near travel
  simp_rw [T.eval]
  exact (T.sup x y).comp τ_tendsto

lemma Sample.sup (hx : Sample d T l x f) (hy : Sample d T l y g) :
    Sample d T l (x ⊔ y) (fun i => f i ⊔ g i) :=
  sample_near (fun n => (hx n).sup (hy n)) (near_sup x y)
    (.of_forall fun _ => near_sup ..)

lemma near_inf (x y : T.space A) :
    Near (x ⊓ y) (fun n => travel T x (τ n) ⊓ travel T y (τ n)) := by
  unfold Near travel
  simp_rw [T.eval]
  exact (T.inf x y).comp τ_tendsto

lemma Sample.inf (hx : Sample d T l x f) (hy : Sample d T l y g) :
    Sample d T l (x ⊓ y) (fun i => f i ⊓ g i) :=
  sample_near (fun n => (hx n).inf (hy n)) (near_inf x y)
    (.of_forall fun _ => near_inf ..)

variable (d T l)

theorem existence : Nonempty (TitsDisintegration d T l) := by
  choose p hp using fun A (x : T.space A) => has_sample d T l x
  let D : Disintegration T.space μ (fun i => (l i).space) := {
    rep := p _
    integrable_dist_sq x y := ((hp _ x).avg_dist_sq (hp _ y)).integrable
    integral_dist_sq x y := ((hp _ x).avg_dist_sq (hp _ y)).integral_eq
    rep_zero A := (hp _ _).unique (sample_zero A)
    rep_shift x t := (hp _ _).unique ((hp _ x).shift t)
    rep_act e x := (hp _ _).unique ((hp _ x).act e)
    rep_sum h x y := (hp _ _).unique ((hp _ x).sum (hp _ y) h)
    rep_mul x y := (hp _ _).unique ((hp _ x).mul (hp _ y))
    rep_sup x y := (hp _ _).unique ((hp _ x).sup (hp _ y))
    rep_inf x y := (hp _ _).unique ((hp _ x).inf (hp _ y))
  }
  exact ⟨{
    toDisintegration := D
    rel_iff x _ := ⟨fun hx => ((hp _ x).congr hx).eval,
      fun h => (hp _ x).unique fun _ => h _⟩
    represents_iff _ :=
      ⟨fun ⟨x, hx⟩ t => ⟨_, ((hp _ x).congr hx).eval t⟩,
        fun h => (of_represented d T l h).imp fun x => (hp _ x).unique⟩
    avg_J x := (hp _ x).avg_J
  }⟩

end RaysAgg
end

end OAI.NumberTheory.Langlands.LMS
