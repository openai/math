module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
import OAI.NumberTheory.Transcendence.Geo.QC.Series

/-!
# Plane annuli and Laurent calculus

Uses and adapts Geo.QC.Series (especially Box.approx).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open Set Filter Metric
open scoped Topology

variable {r R : ℝ} {f g h : ℂ → ℂ} {z : ℂ}

/-- Open plane annulus. -/
def hoop (r R : ℝ) := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}

lemma open_hoop {r R : ℝ} : IsOpen (hoop r R) :=
  isOpen_Ioo.preimage continuous_norm

-- Also Geo.QC.Runge private shell_conn; short, avoid extra dependencies.
lemma conn_hoop {r R : ℝ} (hr : 0 ≤ r) : IsPreconnected (hoop r R) := by
  let f (p : ℝ × ℝ) := p.1 * Complex.exp (p.2 * Complex.I)
  have h : hoop r R = f '' (Ioo r R ×ˢ univ) := by
    ext z
    constructor
    · exact fun hz => ⟨(‖z‖,z.arg), ⟨hz,trivial⟩,Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨a,b⟩,⟨⟨ha,hR⟩,_⟩,rfl⟩
      have he : ‖f (a,b)‖ = a := by simp [f, abs_of_pos (hr.trans_lt ha)]
      exact ⟨he.symm ▸ ha,by rwa [he]⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by unfold f; fun_prop)

open TopologicalSpace QC.Laurent in
-- Adapted from Box.approx to retain Laurent conclusion.
lemma hoop_sum (hr : 0 ≤ r) (hR : r < R) (hg : AnalyticOnNhd ℂ g (hoop r R)) :
    ∃ c : ℤ → ℂ, ∀ z ∈ hoop r R,
      HasSum (fun i : ℤ => c i * z ^ i) (g z) ∧
      ∃ M : ℤ → ℝ, Summable M ∧ ∀ᶠ w in 𝓝 z, ∀ i : ℤ, ‖c i * w ^ i‖ ≤ M i := by
  obtain ⟨a,hal,hah⟩ := exists_between hR
  have ha := hr.trans_lt hal
  let b : Box Unit :=
    { ax := fun _ => hoop r R
      isOpen_ax := fun _ => open_hoop
      preconnected := fun _ => conn_hoop hr
      radial := fun _ _ _ hz hw => ⟨hw ▸ hz.1,hw ▸ hz.2⟩
      refPt := fun _ => a
      ref_mem := fun _ => by simpa [hoop, abs_of_pos ha] using And.intro hal hah
      ref_ne := fun _ => by exact_mod_cast ha.ne' }
  let j (p : ℂ × (Unit → ℂ)) := p.2 ()
  have h : IsHol (⊤ : Opens ℂ) b (g ∘ j) :=
    ⟨fun p hx => (hg (j p) (hx.2 ())).comp (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ)
        ()).analyticAt _).comp analyticAt_snd)⟩
  let v (z : ℂ) : ℂ × (Unit → ℂ) := (0,fun _ => z)
  let e : ℤ ≃ (Unit → ℤ) := ⟨fun i _ => i, fun j => j (), fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun i => coeff b (g ∘ j) (e i) 0,fun z hz => ?_⟩
  have hz' : (v z).2 ∈ b.domain := fun _ => hz
  obtain ⟨M,hM,hm⟩ := h.expansion.normal (p := (0:ℂ)) trivial hz'
  refine ⟨?_, M ∘ e, e.summable_iff.mpr hM, ?_⟩
  · simpa [v,term,mono,j,e,Function.comp_def] using e.hasSum_iff.mpr (h.hasSum (p := 0) trivial hz')
  · filter_upwards [(show ContinuousAt v z by unfold v; fun_prop).eventually hm] with w hw i
    simpa [v,term,mono,e] using hw (e i)

lemma hoop_approx {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (hoop r R)) {K : Set ℂ} (hK : IsCompact K)
    (hK' : K ⊆ hoop r R) {ε : ℝ} (he : 0 < ε) :
    ∃ f, MeromorphicAt f 0 ∧ (∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ f z) ∧
      ∀ z ∈ K, ‖g z - f z‖ ≤ ε := by
  obtain ⟨c,hc⟩ := hoop_sum hr hR hg
  have hu : TendstoLocallyUniformlyOn (fun d z => ∑ i ∈ d, c i * z ^ i) g atTop K := by
    intro u hu z hz
    obtain ⟨M,hM,hm⟩ := (hc z (hK' hz)).2
    obtain ⟨S,hS,hs⟩ := eventually_iff_exists_mem.mp hm
    refine ⟨K ∩ S, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hS), ?_⟩
    filter_upwards [tendstoUniformlyOn_tsum hM (f := fun i z => c i * z ^ i)
      (fun i z hz => hs _ hz i) _ hu] with d hd w hw
    rw [← (hc w (hK' hw.1)).1.tsum_eq]
    exact hd _ hw.2
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp hu
  obtain ⟨d, hd⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε he).exists
  refine ⟨∑ i ∈ d, fun z => c i * z ^ i, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact MeromorphicAt.sum fun i _ =>
      analyticAt_const.meromorphicAt.mul (analyticAt_id.meromorphicAt.zpow _)
  · exact Finset.analyticAt_sum _ fun i _ => analyticAt_const.mul (analyticAt_id.zpow hz)
  · rw [← dist_eq_norm, Finset.sum_apply]
    exact (hd _ hz).le

lemma hoop_nonempty (hr : 0 ≤ r) (hR : r < R) : (hoop r R).Nonempty := by
  obtain ⟨a,ha,hb⟩ := exists_between hR
  exact ⟨a, by simpa [hoop,abs_of_pos (hr.trans_lt ha)] using And.intro ha hb⟩

lemma hoop_ne (hr : 0 ≤ r) (hz : z ∈ hoop r R) : z ≠ 0 :=
  norm_pos_iff.mp (hr.trans_lt hz.1)

lemma hoop_lp : hoop 0 R = LaurentSeries.punctured R := by
  ext; simp [hoop,LaurentSeries.punctured]

lemma hoop_punct (hR : 0 < R) : hoop 0 R ∈ 𝓝[≠] (0:ℂ) :=
  hoop_lp.symm ▸ LaurentSeries.punctured_mem hR

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
