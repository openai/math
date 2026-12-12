module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.AnnularPrimitives

/-!
# Approximate annealed units

On a closed subannulus A, approximate f=z^i exp(g):
* approximate g to get a new function z^i exp(h) defined, nonzero,
  on even the punctured plane;
* approximate that on a much larger closed annulus by a Laurent
  polynomial (hence still no zeros there).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open Set Filter Metric
open scoped Topology

variable {r R : ℝ} {f g h : ℂ → ℂ} {z : ℂ}

def bezel (r R : ℝ) := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

lemma compact_bezel : IsCompact (bezel r R) :=
  (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)

variable {a b : ℝ}

lemma bezel_hoop (ha : r < a) (hb : b < R) : bezel a b ⊆ hoop r R :=
  fun _ hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩

lemma hoop_bezel : hoop r R ⊆ bezel r R :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

lemma hoop_mono (ha : r ≤ a) (hb : b ≤ R) : hoop a b ⊆ hoop r R :=
  fun _ hz => ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩

open Complex

private def Good (f : ℂ → ℂ) (z : ℂ) := AnalyticAt ℂ f z ∧ f z ≠ 0

variable {A B : Set ℂ} {ε : ℝ}

private lemma firstApprox (hr : 0 ≤ r) (hR : r < R)
    (hf : ∀ z ∈ hoop r R, Good f z) (hk : IsCompact A) (ha : A ⊆ hoop r R) (he : 0 < ε) :
    ∃ g, (∀ z, z ≠ 0 → Good g z) ∧ ∀ z ∈ A, dist (g z) (f z) < ε := by
  obtain ⟨i,u,hu,heq⟩ := hoopFactor hr hR (fun _ h => (hf _ h).1) (fun _ h => (hf _ h).2)
  have hev : ∀ᶠ x in 𝓝 0, ∀ z ∈ A, dist (z^i * exp (u z - x)) (f z) < ε := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    have cu := (hu _ (ha hz)).continuousAt
    have cf := (hf _ (ha hz)).1.continuousAt
    have hn := hoop_ne hr (ha hz)
    apply (show ContinuousAt (fun p => dist (p.2^i * exp (u p.2 - p.1)) (f p.2)) (0,z) by
      fun_prop (disch := simp_all)).eventually (p := (· < ε))
    exact gt_mem_nhds (by simpa [← heq _ (ha hz)])
  obtain ⟨δ,hd,hδ⟩ := nhds_basis_closedBall.eventually_iff.mp hev
  obtain ⟨h,-,hh,hc⟩ := hoop_approx hr hR hu hk ha hd
  refine ⟨fun z => z^i * exp (h z), fun z hn =>
    ⟨(analyticAt_id.zpow hn).mul (hh z hn).cexp,mul_ne_zero (zpow_ne_zero _ hn) (exp_ne_zero _)⟩,
    fun z hz => ?_⟩
  simpa using hδ (mem_closedBall_zero_iff.mpr (hc _ hz)) z hz

lemma hoopApprox (hr : 0 ≤ r) (hR : r < R)
    (hf : AnalyticOnNhd ℂ f (hoop r R)) (hn : ∀ z ∈ hoop r R, f z ≠ 0)
    (hA : IsCompact A) (hB : IsCompact B) (hab : A ⊆ B)
    (ha : A ⊆ hoop r R) (hb : B ⊆ hoop 0 R) (he : 0 < ε) :
    ∃ h, MeromorphicAt h 0 ∧ (∀ z, z ≠ 0 → AnalyticAt ℂ h z) ∧
      (∀ z ∈ B, h z ≠ 0) ∧ ∀ z ∈ A, ‖h z - f z‖ ≤ ε := by
  obtain ⟨g,hg,hc⟩ := firstApprox hr hR (fun z hz => ⟨hf z hz, hn z hz⟩) hA ha (half_pos he)
  have h' z (hz : z ∈ hoop 0 R) := hg z (hoop_ne le_rfl hz)
  obtain ⟨d,hd,hb'⟩ := hB.exists_forall_le'
    (fun z hz => (h' z (hb hz)).1.continuousAt.norm.continuousWithinAt)
    (fun _ hz => norm_pos_iff.mpr (h' _ (hb hz)).2)
  obtain ⟨h,hm,hh,hc'⟩ := hoop_approx le_rfl (hr.trans_lt hR) (fun _ hz => (h' _ hz).1)
    hB hb (lt_min (half_pos he) (half_pos hd))
  refine ⟨h,hm,hh,fun z hz e => ?_,fun z hz => ?_⟩
  · have := (le_min_iff.mp (hc' z hz)).2
    rw [e, sub_zero] at this
    exact not_le_of_gt (half_lt_self hd) ((hb' z hz).trans this)
  · rw [← dist_eq_norm]
    refine (dist_triangle _ (g z) _).trans ((add_le_add ?_ (hc _ hz).le).trans (add_halves ε).le)
    rw [dist_comm,dist_eq_norm]
    exact (le_min_iff.mp (hc' z (hab hz))).1

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
