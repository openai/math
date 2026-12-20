module

public import OAI.NumberTheory.ShaAV.Analytic.Convergence
import OAI.NumberTheory.RankCircuits.EC.Coefficient

/-!
# Cauchy coefficient estimates and uniqueness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

private lemma separating [Fintype ι] (t : Finset (ι →₀ ℕ)) :
    ∃ k : ι → ℕ, Set.InjOn (fun d : ι →₀ ℕ => ∑ i, k i * d i) t := by
  classical
  have aux (s : Finset ι) : ∃ k : ι → ℕ, ∀ d ∈ t, ∀ e ∈ t,
      (∑ i ∈ s, k i * d i) = ∑ i ∈ s, k i * e i → ∀ i ∈ s, d i = e i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨k, hk⟩ := ih
      let N := (t.sup fun d => d i) + 1
      have hm d (hd : d ∈ t) : d i < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun d => d i) hd)
      let k' j := if j = i then 1 else N * k j
      have eq (d : ι →₀ ℕ) :
          (∑ j ∈ insert i s, k' j * d j) = d i + N * (∑ j ∈ s, k j * d j) := by
        rw [Finset.sum_insert hi, show k' i = 1 by simp [k'], one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≠ i := by rintro rfl; contradiction
        simp [k', this, mul_assoc]
      refine ⟨k', fun d hd e he h => ?_⟩
      rw [eq, eq] at h
      have hi' : d i = e i := by
        simpa [Nat.mod_eq_of_lt (hm _ hd), Nat.mod_eq_of_lt (hm _ he)] using
          congrArg (· % N) h
      rw [hi', add_right_inj, mul_right_inj' (Nat.succ_ne_zero _)] at h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi'
      · exact hk d hd e he h j hj
  obtain ⟨k, hk⟩ := aux Finset.univ
  exact ⟨k, fun _ hd _ he h =>
    DFunLike.ext _ _ fun i => hk _ hd _ he h i (Finset.mem_univ _)⟩

variable [Finite ι]

lemma cauchy_poly_torus (w : World) (p : MvPolynomial ι ℂ) (x : ι → ℂ)
    (h : ∀ y, (∀ i, w.v (y i) = w.v (x i)) → w.v (p.eval y) ≤ B) (d : ι →₀ ℕ) :
    w.v (p.coeff d * monomialValue d x) ≤ B := by
  by_cases hd : d ∈ p.support
  · letI := Fintype.ofFinite ι
    obtain ⟨k, hk⟩ := separating p.support
    let m (e : ι →₀ ℕ) := ∑ i, k i * e i
    let c (e : ι →₀ ℕ) := p.coeff e * monomialValue e x
    have bound (z : ℂ) (hz : w.v z = w.v 1) :
        w.v (∑ e ∈ p.support, c e * z ^ m e) ≤ B := by
      have eq : (∑ e ∈ p.support, c e * z ^ m e) = p.eval (fun i => x i * z ^ k i) := by
        rw [MvPolynomial.eval_eq']
        simp only [c, monomialValue, Finsupp.prod_pow, mul_pow, Finset.prod_mul_distrib,
          ← pow_mul, Finset.prod_pow_eq_pow_sum, m, mul_assoc]
      rw [eq]
      exact h _ fun i => by simp [hz]
    simpa only [one_pow, mul_one] using w.cauchy p.support m c hk 1 bound hd
  · have hz : p.coeff d = 0 := by simpa using hd
    rw [hz, zero_mul, map_zero]
    exact (w.v.nonneg _).trans (h x fun _ => rfl)

/-- Cauchy's estimate, assuming a bound on just a single polytorus. -/
lemma HasSeries.cauchy_torus (hf : w.HasSeries r f F) (hx : x ∈ w.disc r)
    (h : ∀ y, (∀ i, w.v (y i) = w.v (x i)) → w.v (f y) ≤ B) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨t, hd, ht⟩ := ((eventually_finset_mem_atTop d).and
    (hf.eventually_trunc hx he)).exists
  rw [← coeff_truncPoly_of_mem F hd]
  refine w.cauchy_poly_torus _ _ (fun y hy => ?_) d
  rw [add_comm]
  exact (show w.v _ ≤ _ by simpa using w.v.sub_le ((truncPoly t F).eval y) (f y) 0).trans
    (add_le_add (ht y fun i => (hy i).le) (h y hy))

lemma Gauss.coeffBound (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) :
    w.CoeffBound r F B := by
  intro d
  let φ (a : ℝ) := w.v (coeff d F) * (a ^ d.degree * monomialValue d r)
  have hφ : Continuous φ := by unfold φ; fun_prop
  suffices φ 1 ≤ B from by simpa [φ] using this
  apply le_of_tendsto (hφ.continuousWithinAt (s := Set.Iio 1))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha
  change a < 1 at ha'
  choose x hx hx' using fun i => w.dense_values (mul_pos ha (hr i)).le
    (show a * r i < r i from mul_lt_of_lt_one_left (hr i) ha')
  have h := hF.converges.hasSeries.cauchy_torus hx'
    (fun y hy => hF.bound y fun i => (hy i).trans_lt (hx' i)) d
  rw [map_mul, v_monomialValue] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (w.v.nonneg _)) h
  rw [← monomialValue_const, ← monomialValue_mul]
  exact monomialValue_mono d (fun i => (mul_pos ha (hr i)).le) fun i => (hx i).le

lemma Gauss.coeff (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) (d : ι →₀ ℕ) :
    w.v (coeff d F) * d.prod (fun i n => r i ^ n) ≤ B :=
  hF.coeffBound hr d

lemma Gauss.coeff_uniform {r : ℝ} (hF : w.Gauss (fun _ => r) F B) (hr : 0 < r)
    (d : ι →₀ ℕ) : w.v (MvPowerSeries.coeff d F) * r ^ d.degree ≤ B := by
  rw [← monomialValue_const]
  exact hF.coeffBound (fun _ => hr) d

lemma Gauss.eq_zero {F : MvPowerSeries ι ℂ} (hF : w.Gauss r F 0)
    (hr : ∀ i, 0 < r i) : F = 0 := by
  ext d
  have hv : w.v (MvPowerSeries.coeff d F) ≤ 0 := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact hF.coeffBound hr d) (monomialValue_pos d hr)
  simpa using le_antisymm hv (w.v.nonneg _)

omit [Finite ι] in
lemma HasSeries.sub (hf : w.HasSeries r f F) (hg : w.HasSeries r g G) :
    w.HasSeries r (fun x => f x - g x) (F - G) := by
  intro x hx
  rw [sums_iff, hasSum_iff]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  exact (sums_iff.mp (hf x hx)).limit.sub (sums_iff.mp (hg x hx)).limit

lemma HasSeries.unique (hf : w.HasSeries r f F) (hg : w.HasSeries r f G)
    (hr : ∀ i, 0 < r i) : F = G :=
  sub_eq_zero.mp (((hf.sub hg).gauss (B := 0) (fun _ _ => by simp)).eq_zero hr)

lemma HasSeries.unique_of_disc (hf : w.HasSeries r f F) (hg : w.HasSeries s f G)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) : F = G :=
  (hf.restrict (s := r ⊓ s) inf_le_left).unique (hg.restrict inf_le_right)
    fun i => lt_min (hr i) (hs i)

lemma HasSeries.series_eq (hf : w.HasSeries r f F) (hr : ∀ i, 0 < r i) :
    w.series f = F := by
  have : ∃ s, (∀ i, 0 < s i) ∧ w.HasSeries s f (w.series f) :=
    Classical.epsilon_spec (show ∃ G s, (∀ i, 0 < s i) ∧ w.HasSeries s f G from ⟨F, r, hr, hf⟩)
  obtain ⟨_, hs, hg⟩ := this
  exact hg.unique_of_disc hf hs hr

lemma Converges.ext (hF : w.Converges r F) (hG : w.Converges r G)
    (hr : ∀ i, 0 < r i) (h : ∀ x ∈ w.disc r, w.sum F x = w.sum G x) : F = G :=
  (hF.hasSeries.congr (fun x => h x)).unique hG.hasSeries hr

lemma Converges.series_sum (hF : w.Converges r F) (hr : ∀ i, 0 < r i) :
    w.series (w.sum F) = F :=
  hF.hasSeries.series_eq hr

/-! ### Stability of Gauss bounds under limits -/

omit [Finite ι] in
lemma Gauss.of_pos (h : (∀ i, 0 < r i) → w.Gauss r F B) : w.Gauss r F B :=
  ⟨fun _ hx => (h (w.disc_pos hx)).converges _ hx,
    fun _ hx => (h (w.disc_pos hx)).bound _ hx⟩

variable {α : Type*} {l : Filter α} [l.NeBot] {P : α → MvPowerSeries ι ℂ}

lemma limit_sum_of_gauss (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) (hx : x ∈ w.disc r) :
    w.Limit l (fun a => w.sum (P a) x) (w.sum F x) :=
  limit_sum_of_coeffBound (h.mono fun _ ha => ha.coeffBound (w.disc_pos hx)) hc hx

lemma gauss_of_limit (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) : w.Gauss r F B := by
  refine Gauss.of_pos fun hr => ⟨?_, fun x hx => ?_⟩
  · exact (coeffBound_of_limit (h.mono fun _ ha => ha.coeffBound hr) hc).converges
  · exact le_of_tendsto (limit_sum_of_gauss h hc hx).norm
      (h.mono fun _ ha => ha.bound x hx)

lemma gauss_limit (w : World) (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, ∀ᶠ a in l, coeff d (P a) = coeff d F) : w.Gauss r F B :=
  gauss_of_limit h (fun d => limit_const.congr (EventuallyEq.symm (hc d)))

lemma hasSeries_of_limit (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F))
    (hv : ∀ x ∈ w.disc r, w.Limit l (fun a => w.sum (P a) x) (f x)) :
    w.HasSeries r f F :=
  (gauss_of_limit h hc).converges.hasSeries.congr fun _ hx =>
    (limit_sum_of_gauss h hc hx).unique (hv _ hx)

omit [Finite ι] in
lemma hasSeries_of_smaller
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → w.HasSeries s f F) :
    w.HasSeries r f F := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := w.exists_disc hx
  exact h s (w.disc_pos hx) hs x hx

end OAI.NumberTheory.RankCircuits.EC.World
