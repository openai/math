module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.AnnularSplitting

/-!
# Immersion gluing with nonvanishing derivative on the interior band

Solve
`F + h' = g = D (1 + p q)`.
Here F nonzero given on an annulus; D approximates it on the
overlap and is defined meromorphically throughout disk, nonzero
to a very small radius. Corrections h small holomorphic on the
exterior, q small holomorphic in disk; thus no new zeros there
down to the same small radius. Key: we can choose p (meromorphic
at 0) so D p on overlap is close enough to the desired factor
`z^{-n}` for solvability of the split; moreover p can be fixed
*before* choosing D (so have advance control of its size in
the required band).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line BoundedFunctions

variable {a b r s R t : ℝ} {F : ℂ → ℂ}

private lemma pick_p (ha : 0 < a) (hab : a < b)
    (hf : AnalyticOnNhd ℂ F (hoop a b)) (hn : ∀ z ∈ hoop a b, F z ≠ 0)
    {A : Set ℂ} (hk : IsCompact A) (hsub : A ⊆ hoop a b)
    (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ p, MeromorphicAt p 0 ∧ (∀ z, z ≠ 0 → AnalyticAt ℂ p z) ∧
      ∃ η > (0:ℝ), ∀ z ∈ A, ∀ x, ‖x - F z‖ ≤ η → ‖x * p z - (z^n)⁻¹‖ ≤ δ := by
  let k (z : ℂ) := (z^n)⁻¹
  have hk' : AnalyticOnNhd ℂ k (hoop a b) :=
    fun _ hz => (analyticAt_id.pow n).inv (pow_ne_zero _ (hoop_ne ha.le hz))
  let u := k / F
  have hu : AnalyticOnNhd ℂ u (hoop a b) := hk'.div hf hn
  have h : ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ z ∈ A,
      ‖(p.1 + F z) * (u z - p.2) - k z‖ < δ := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    have hf' := (hf z (hsub hz)).continuousAt
    have hu' := (hu z (hsub hz)).continuousAt
    have hk'' := (hk' z (hsub hz)).continuousAt
    have hc : ContinuousAt (fun p : (ℂ × ℂ) × ℂ =>
        ‖(p.1.1 + F p.2) * (u p.2 - p.1.2) - k p.2‖) (0,z) := by fun_prop
    exact hc.eventually (p := (· < δ)) (gt_mem_nhds (by simpa [u,mul_div_cancel₀ _ (hn z (hsub hz))]))
  obtain ⟨η,he,hη⟩ := nhds_basis_closedBall.eventually_iff.mp h
  obtain ⟨p,hm,hp,hc⟩ := hoop_approx ha.le hab hu hk hsub he
  refine ⟨_,hm,hp,η,he,fun z hz x hx => ?_⟩
  have hb : (x - F z,u z - p z) ∈ closedBall 0 η :=
    mem_closedBall_zero_iff.mpr (max_le hx (hc z hz))
  simpa [k] using (hη hb z hz).le

variable [IsSurface S] [CompactSpace S] {c : Tile S}

lemma Basin.gush (hc : Basin c R) (ht : 0 < t) (ha : t < a)
    (hs : a < s) (hR : s < R) (hb : R < b) (hf : AnalyticOnNhd ℂ F (hoop a b))
    (hn : ∀ z ∈ hoop a b, F z ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ (h : BoundedFunctions (outside c s)) (g : ℂ → ℂ), ‖h‖ ≤ ε ∧ MeromorphicAt g 0 ∧
      AnalyticOnNhd ℂ g (hoop 0 R) ∧ (∀ z ∈ hoop t R, g z ≠ 0) ∧
      ∀ z ∈ hoop s R, F z + deriv (tap h ∘ c) z = g z := by
  obtain ⟨r,hr,hrs⟩ := exists_between hs
  have ha0 := ht.trans ha
  have pos := ha0.trans hr
  have hab := hs.trans (hR.trans hb)
  obtain ⟨n,sp⟩ := hc.spill pos.le hrs hR
  obtain ⟨δ,d,st⟩ := sp.stable (hc.mono hR.le).out hoop_ball (hoop_mono hrs.le le_rfl)
    (fun _ hz => ⟨hc.on_ball (hoop_ball hz),hc.region hz⟩)
  obtain ⟨p,mp,hp,η,hη,picks⟩ := pick_p ha0 hab hf hn compact_bezel (bezel_hoop hr hb) n d
  have ev : ∀ᶠ x in 𝓝 0, ∀ z ∈ bezel t R, 1 + p z * x ≠ 0 := by
    apply compact_bezel.eventually_forall_of_forall_eventually
    intro z hz
    have := (hp z (norm_pos_iff.mp (ht.trans_le hz.1))).continuousAt
    exact (show ContinuousAt (fun w => 1 + p w.2 * w.1) (0,z) by fun_prop).eventually_ne (by simp)
  obtain ⟨v,hv,safe⟩ := nhds_basis_closedBall.eventually_iff.mp ev
  obtain ⟨β,hβ,ct⟩ := st _ (lt_min he hv)
  obtain ⟨D,mD,hD,nD,approx⟩ := hoopApprox ha0.le hab hf hn compact_bezel compact_bezel
    (fun _ hz => ⟨(ha.trans hr).le.trans hz.1,hz.2⟩)
    (bezel_hoop hr hb) (bezel_hoop ht hb) (lt_min hη hβ)
  have tk : Tiny (hoop r R) (D * p - fun z => (z^n)⁻¹) δ := by
    intro z hz
    have ne := hoop_ne pos.le hz
    exact ⟨((hD z ne).mul (hp z ne)).sub ((analyticAt_id.pow n).inv (pow_ne_zero _ ne)),
      picks z (hoop_bezel hz) _ (le_min_iff.mp (approx _ (hoop_bezel hz))).1⟩
  have ty : Tiny (hoop r R) (D - F) β := fun z hz =>
    ⟨(hD z (hoop_ne pos.le hz)).sub (hf _ (hoop_mono hr.le hb.le hz)),
      (le_min_iff.mp (approx _ (hoop_bezel hz))).2⟩
  obtain ⟨h,q,hh,hq,eq⟩ := ct _ tk _ ty
  have aq z (hz : z ∈ ball 0 R) := holAt_iff_analyticAt.mp (q.hol isOpen_ball hz)
  refine ⟨h,fun z => D z * (1 + p z * tap q z),(le_min_iff.mp hh).1,?_,?_,?_,?_⟩
  · exact mD.mul (analyticAt_const.meromorphicAt.add
      (mp.mul (aq _ (mem_ball_self (ha0.trans (hs.trans hR)))).meromorphicAt))
  · intro z hz
    have nz := hoop_ne le_rfl hz
    exact (hD z nz).mul (analyticAt_const.add ((hp z nz).mul (aq z (hoop_ball hz))))
  · intro z hz
    have hz' := hoop_bezel hz
    exact mul_ne_zero (nD z hz') (safe (mem_closedBall_zero_iff.mpr
      ((q.bound z).trans (le_min_iff.mp hq).2)) z hz')
  · intro z hz
    have e := eq z hz
    rw [Pi.mul_apply,Pi.sub_apply] at e
    linear_combination -e

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
