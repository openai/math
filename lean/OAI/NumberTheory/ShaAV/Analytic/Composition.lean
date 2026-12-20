module

public import OAI.NumberTheory.ShaAV.Analytic.Schwarz

/-!
# Composition and formal substitution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f : (ι → ℂ) → ℂ} {F : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

section

variable [Finite ι]

/-- Uniformly strict bound on smaller discs if the constant term
satisfies a strict bound. -/
lemma Analytic.strict_bound (hf : w.Analytic r f)
    (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B) (h₀ : w.v (f 0) < B)
    (hs : ∀ i, s i < r i) :
    ∃ A, A < B ∧ ∀ x ∈ w.cdisc s, w.v (f x) ≤ A := by
  obtain ⟨a, ha, ha', has⟩ := exists_mul hs
  let D := w.v (f 0)
  have hD : 0 ≤ D := w.v.nonneg _
  have hB : 0 < B := hD.trans_lt h₀
  have hlim : Tendsto (fun n : ℕ => (D / B) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hD hB.le) ((div_lt_one hB).mpr h₀)
  have hgap : 0 < (1 - a) / (1 + a) := by
    exact div_pos (sub_pos.mpr ha') (by positivity)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hgap)).exists
  change (D / B) ^ n < _ at hn
  rw [div_pow, div_lt_div_iff₀ (pow_pos hB _) (by positivity)] at hn
  have hlt : D ^ n + a * (B ^ n + D ^ n) < B ^ n := by linarith
  obtain ⟨A, hA, hA', hA''⟩ :
      ∃ A : ℝ, 0 < A ∧ A < B ∧ D ^ n + a * (B ^ n + D ^ n) < A ^ n := by
    apply Eventually.exists (f := 𝓝[<] B)
    exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hB)).and
      (Eventually.and self_mem_nhdsWithin
        ((continuous_id'.pow n).continuousWithinAt.eventually (lt_mem_nhds hlt)))
  refine ⟨A, hA', fun x hx => ?_⟩
  have hg := (hf.pow n).sub (w.analytic_const r (f 0 ^ n))
  have hb' (y) (hy : y ∈ w.disc r) :
      w.v (f y ^ n - f 0 ^ n) ≤ B ^ n + D ^ n := by
    rw [sub_eq_add_neg]
    apply (w.v.add_le _ _).trans
    rw [w.v.map_neg, map_pow, map_pow]
    exact add_le_add (pow_le_pow_left₀ (w.v.nonneg _) (hb y hy) n) le_rfl
  have h := hg.schwarz (sub_self _) hb' (w.cdisc_subset_disc hs hx) ha.le
    (fun i => (hx i).trans (has i).le)
  have h' : w.v (f x ^ n) ≤ D ^ n + a * (B ^ n + D ^ n) :=
    v_le_of_approx h (by rw [map_pow])
  rw [map_pow] at h'
  exact le_of_not_ge fun hge =>
    hA''.not_ge ((pow_le_pow_left₀ hA.le hge n).trans h')

lemma Analytic.strict_bound_of_lt (hf : w.Analytic r f)
    (hb : ∀ x ∈ w.disc r, w.v (f x) < B) (hs : ∀ i, s i < r i) :
    ∃ A, A < B ∧ ∀ x ∈ w.cdisc s, w.v (f x) ≤ A := by
  by_cases hr : ∀ i, 0 < r i
  · exact hf.strict_bound (fun x hx => (hb x hx).le) (hb _ (w.zero_mem_disc hr)) hs
  · obtain ⟨A, hA⟩ := exists_lt B
    exact ⟨A, hA, fun _ hx => (hr (w.disc_pos (w.cdisc_subset_disc hs hx))).elim⟩

end

variable {κ : Type*} {t u : κ → ℝ} {y : κ → ℂ}
  {g : ι → (κ → ℂ) → ℂ} {G : ι → MvPowerSeries κ ℂ}

section
variable [Finite κ]

lemma hasSeries_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.HasSeries t (g i) (G i)) :
    w.HasSeries t (fun x => p.eval (fun i => g i x)) (p.aeval G) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact w.hasSeries_C t c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    exact hp.mul (hg i)

lemma converges_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.Converges t (G i)) : w.Converges t (p.aeval G) :=
  (w.hasSeries_aeval p fun i => (hg i).hasSeries).converges

lemma sum_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.Converges t (G i)) (hy : y ∈ w.disc t) :
    w.sum (p.aeval G) y = p.eval (fun i => w.sum (G i) y) :=
  (w.hasSeries_aeval p fun i => (hg i).hasSeries).sum_eq hy

lemma analytic_eval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.Analytic t (g i)) :
    w.Analytic t (fun x => p.eval (fun i => g i x)) :=
  (w.hasSeries_aeval p fun i => (hg i).hasSeries).analytic

lemma exists_cdisc_maps (hg : ∀ i, w.Analytic t (g i))
    (hmap : ∀ x ∈ w.disc t, (fun i => g i x) ∈ w.disc r) (hu : ∀ i, u i < t i) :
    ∃ s, (∀ i, s i < r i) ∧ ∀ x ∈ w.cdisc u, (fun i => g i x) ∈ w.cdisc s := by
  choose s hs hs' using fun i =>
    (hg i).strict_bound_of_lt (fun x hx => hmap x hx i) hu
  exact ⟨s, hs, fun x hx i => hs' i x hx⟩

/-- Composition of analytic functions. -/
lemma Analytic.comp (hf : w.Analytic r f) (hg : ∀ i, w.Analytic t (g i))
    (hmap : ∀ x ∈ w.disc t, (fun i => g i x) ∈ w.disc r) :
    w.Analytic t (fun x => f (fun i => g i x)) := by
  intro u hu
  obtain ⟨s, hs, hs'⟩ := exists_cdisc_maps hg hmap hu
  refine polyApprox_of_approx fun ε he => ?_
  obtain ⟨p, hp⟩ := hf s hs ε he
  exact ⟨_, w.analytic_eval p hg u hu, fun x hx => hp _ (hs' x hx)⟩

end

lemma eventually_coeff_subst_truncPoly (F : MvPowerSeries ι ℂ)
    (hG : HasSubst G) (d : κ →₀ ℕ) :
    ∀ᶠ t in atTop, coeff d ((truncPoly t F).aeval G) = coeff d (subst G F) := by
  classical
  let c e := coeff d (monomialValue e G)
  have hfin : (Function.support (fun e => coeff e F • c e)).Finite :=
    coeff_subst_finite hG F d
  filter_upwards [eventually_ge_atTop hfin.toFinset] with t ht
  rw [← subst_coe, coeff_subst hG, coeff_subst hG]
  congr 1
  ext e
  rw [MvPolynomial.coeff_coe, coeff_truncPoly]
  split
  · rfl
  · rename_i he
    rw [zero_smul]
    exact (not_ne_iff.mp fun h => he (ht (hfin.mem_toFinset.mpr h))).symm

variable [Finite ι] [Finite κ]

/-- Composition of analytic functions agrees with formal substitution
when the inner functions vanish at zero. -/
lemma HasSeries.subst (hf : w.HasSeries r f F) (hg : ∀ i, w.HasSeries t (g i) (G i))
    (h₀ : ∀ i, MvPowerSeries.constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ w.disc t, (fun i => g i x) ∈ w.disc r) :
    w.HasSeries t (fun x => f (fun i => g i x)) (subst G F) := by
  refine hasSeries_of_smaller fun u _ hu => ?_
  have hut : u ≤ t := fun i => (hu i).le
  obtain ⟨s, hs, hs'⟩ := exists_cdisc_maps (fun i => (hg i).analytic) hmap hu
  obtain ⟨M, hM⟩ := hf.converges.bound_trunc hs
  refine hasSeries_of_limit (l := atTop) (B := M)
    (P := fun T => (truncPoly T F).aeval G) ?_ ?_ ?_
  · filter_upwards [hM] with T hT
    exact ((w.hasSeries_aeval _ hg).restrict hut).gauss fun x hx =>
      hT _ (hs' x (w.disc_subset_cdisc hx))
  · intro d
    exact limit_const.congr (EventuallyEq.symm
      (eventually_coeff_subst_truncPoly F (hasSubst_of_constantCoeff_zero h₀) d))
  · intro x hx
    have hx' := w.disc_mono hut hx
    exact (hf _ (hmap x hx')).limit.congr
      (Eventually.of_forall fun _ => ((w.hasSeries_aeval _ hg).sum_eq hx').symm)

lemma Converges.subst (hf : w.Converges r F) (hg : ∀ i, w.Converges t (G i))
    (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ w.disc t, (fun i => w.sum (G i) x) ∈ w.disc r) :
    w.Converges t (subst G F) :=
  (hf.hasSeries.subst (fun i => (hg i).hasSeries) h₀ hmap).converges

lemma Converges.sum_subst (hf : w.Converges r F) (hg : ∀ i, w.Converges t (G i))
    (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ w.disc t, (fun i => w.sum (G i) x) ∈ w.disc r)
    (hy : y ∈ w.disc t) :
    w.sum (MvPowerSeries.subst G F) y = w.sum F (fun i => w.sum (G i) y) :=
  (hf.hasSeries.subst (fun i => (hg i).hasSeries) h₀ hmap).sum_eq hy

lemma Gauss.sum_subst (hf : w.Gauss r F B) (hg : ∀ i, w.Gauss t (G i) (r i))
    (hr : ∀ i, 0 < r i) (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hy : y ∈ w.disc t) :
    w.sum (subst G F) y = w.sum F (fun i => w.sum (G i) y) :=
  hf.converges.sum_subst (fun i => (hg i).converges) h₀
    (fun _ hx i => (hg i).lt (h₀ i) (hr i) hx) hy

/-- Gauss estimates compose under formal substitution. -/
lemma Gauss.subst (hf : w.Gauss r F B) (hg : ∀ i, w.Gauss t (G i) (r i))
    (hr : ∀ i, 0 < r i) (h₀ : ∀ i, constantCoeff (G i) = 0) :
    w.Gauss t (subst G F) B := by
  have hmap : ∀ x ∈ w.disc t, (fun i => w.sum (G i) x) ∈ w.disc r :=
    fun _ hx i => (hg i).lt (h₀ i) (hr i) hx
  exact (hf.converges.hasSeries.subst (fun i => (hg i).converges.hasSeries) h₀ hmap).gauss
    fun _ hx => hf.bound _ (hmap _ hx)

end OAI.NumberTheory.RankCircuits.EC.World
