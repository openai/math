module

public import OAI.NumberTheory.ShaAV.Analytic.Cauchy

/-!
# Analytic functions and power series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

lemma v_le_of_approx {x y : ℂ} {ε : ℝ} (h : w.v (x - y) ≤ ε) (hy : w.v y ≤ B) :
    w.v x ≤ B + ε := by
  simpa [add_comm] using (w.v.add_le (x - y) y).trans (add_le_add h hy)

lemma PolyApprox.bounded_on {S : Set (ι → ℂ)} (hf : w.PolyApprox S f)
    (hS : S ⊆ w.cdisc r) :
    ∃ B, ∀ x ∈ S, w.v (f x) ≤ B := by
  obtain ⟨p, hp⟩ := hf 1 zero_lt_one
  refine ⟨(∑ d ∈ p.support, w.v (p.coeff d) * monomialValue d r) + 1, fun x hx => ?_⟩
  apply v_le_of_approx (y := p.eval x) (by rw [w.v.map_sub]; exact hp x hx)
  rw [MvPolynomial.eval_eq]
  refine (w.triangle_sum _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (v_monomialValue_le d (hS hx)) (w.v.nonneg _)

lemma PolyApprox.bounded (hf : w.PolyApprox (w.cdisc r) f) :
    ∃ B, ∀ x ∈ w.cdisc r, w.v (f x) ≤ B :=
  hf.bounded_on Set.Subset.rfl

lemma Analytic.bounded (hf : w.Analytic r f) (hs : ∀ i, s i < r i) :
    ∃ B, ∀ x ∈ w.cdisc s, w.v (f x) ≤ B :=
  (hf s hs).bounded

variable [Finite ι]

lemma Converges.exists_gauss (hF : w.Converges r F) (hs : ∀ i, s i < r i) :
    ∃ B, w.Gauss s F B := by
  obtain ⟨B, h⟩ := hF.analytic.bounded hs
  exact ⟨B, hF.restrict (fun i => (hs i).le), fun _ hx => h _ (w.disc_subset_cdisc hx)⟩

private lemma hasSeries_of_uniform_approx {α : Type*} {l : Filter α} [l.NeBot]
    {P : α → MvPowerSeries ι ℂ} (hr : ∀ i, 0 < r i)
    (h : ∀ a, w.Converges r (P a)) (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ x ∈ w.disc r, w.v (w.sum (P a) x - f x) ≤ ε) :
    ∃ F, w.HasSeries r f F := by
  have hlim (d : ι →₀ ℕ) : ∃ c, w.Limit l (fun a => coeff d (P a)) c := by
    refine exists_limit fun ε he => ?_
    have he' := half_pos (mul_pos he (monomialValue_pos d hr))
    refine ⟨_, hu _ he', fun a ha b hb' => ?_⟩
    have hg : w.Gauss r (P a - P b) (ε * monomialValue d r) := by
      refine ((h a).hasSeries.sub (h b).hasSeries).gauss fun x hx => ?_
      apply (w.v.sub_le _ (f x) _).trans
      rw [w.v.map_sub (f x)]
      exact (add_le_add (ha x hx) (hb' x hx)).trans_eq (add_halves _)
    apply le_of_mul_le_mul_right _ (monomialValue_pos d hr)
    rw [← map_sub]
    exact hg.coeffBound hr d
  choose c hc using hlim
  have hg : ∀ᶠ a in l, w.Gauss r (P a) (B + 1) :=
    (hu 1 zero_lt_one).mono fun a ha =>
      ⟨h a, fun _ hx => v_le_of_approx (ha _ hx) (hb _ hx)⟩
  exact ⟨c, hasSeries_of_limit hg hc fun _ hx =>
    limit_iff.mpr fun ε he => (hu ε he).mono fun _ ha => ha _ hx⟩

lemma PolyApprox.hasSeries_disc (hf : w.PolyApprox (w.disc r) f) :
    w.HasSeries r f (w.series f) := by
  refine HasSeries.of_pos fun hr => ?_
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p hp using fun n => hf _ (hu n)
  obtain ⟨B, hb⟩ := hf.bounded_on w.disc_subset_cdisc
  obtain ⟨F, hF⟩ := hasSeries_of_uniform_approx (l := atTop)
    hr (fun n => w.converges_poly r (p n)) hb (by
      intro ε he
      filter_upwards [hu'.eventually (gt_mem_nhds he)] with n hn x hx
      rw [sum_poly]
      exact (hp n x hx).trans (le_of_lt hn))
  rwa [hF.series_eq hr]

lemma PolyApprox.hasSeries (hf : w.PolyApprox (w.cdisc r) f) :
    w.HasSeries r f (w.series f) :=
  (hf.restrict w.disc_subset_cdisc).hasSeries_disc

/-- Each analytic function is given by a single power series on the
whole polydisc. -/
lemma Analytic.hasSeries (hf : w.Analytic r f) : w.HasSeries r f (w.series f) :=
  hasSeries_of_smaller fun _ _ hs => (hf _ hs).hasSeries

lemma analytic_iff_hasSeries : w.Analytic r f ↔ w.HasSeries r f (w.series f) :=
  ⟨Analytic.hasSeries, HasSeries.analytic⟩

lemma analytic_iff_exists : w.Analytic r f ↔ ∃ F, w.HasSeries r f F :=
  ⟨fun hf => ⟨_, hf.hasSeries⟩, fun ⟨_, h⟩ => h.analytic⟩

lemma Analytic.converges (hf : w.Analytic r f) : w.Converges r (w.series f) :=
  hf.hasSeries.converges

lemma Analytic.sum_series (hf : w.Analytic r f) (hx : x ∈ w.disc r) :
    w.sum (w.series f) x = f x :=
  hf.hasSeries.sum_eq hx

lemma Analytic.constantCoeff_series (hf : w.Analytic r f) (hr : ∀ i, 0 < r i) :
    constantCoeff (w.series f) = f 0 :=
  hf.hasSeries.constantCoeff hr

lemma Analytic.gauss (hf : w.Analytic r f) (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B) :
    w.Gauss r (w.series f) B :=
  hf.hasSeries.gauss hb

omit [Finite ι] in
lemma polyApprox_of_approx {S : Set (ι → ℂ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, w.PolyApprox S g ∧ ∀ x ∈ S, w.v (g x - f x) ≤ ε) :
    w.PolyApprox S f := by
  intro ε he
  obtain ⟨g, hg, hg'⟩ := h _ (half_pos he)
  obtain ⟨p, hp⟩ := hg _ (half_pos he)
  exact ⟨p, fun x hx => (w.v.sub_le _ (g x) _).trans <|
    (add_le_add (hp x hx) (hg' x hx)).trans_eq (add_halves ε)⟩

omit [Finite ι] in
lemma analytic_of_approx
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → ∀ ε : ℝ, 0 < ε →
      ∃ g, w.Analytic s g ∧ ∀ x ∈ w.disc s, w.v (g x - f x) ≤ ε) :
    w.Analytic r f := by
  refine Analytic.of_pos fun hr t ht => ?_
  choose s hs hs' using fun i => exists_between (max_lt (hr i) (ht i))
  have hts i := (max_lt_iff.mp (hs i)).2
  refine polyApprox_of_approx fun ε he => ?_
  obtain ⟨g, hg, hg'⟩ := h s (fun i => (max_lt_iff.mp (hs i)).1) hs' ε he
  exact ⟨g, hg t hts, fun _ hx => hg' _ (w.cdisc_subset_disc hts hx)⟩

end OAI.NumberTheory.RankCircuits.EC.World
