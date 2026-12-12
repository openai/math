module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DualDifferential
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Annulus

/-!
# Nontrivial ∂̄ obstruction gives nonzero dual section

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Line

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a : S → ℂ} {c : Tile S}

lemma bare_comp {F : ℂ → ℂ} (hF : MeromorphicAt F (f x)) (hf : HolAt f x) :
    (bare S).Mero (F ∘ f) x :=
  (bare_read (chart x)).mpr <| MeromorphicAt.comp_analyticAt (f := F)
    (by simpa [(chart x).zero] using hF) ((chart x).read.mp hf)

lemma image_cut {U : Set S} (hrs : Cut U f) (hs : ∀ y ∈ U, L.Draw s a y) :
    f * a + barr f * s ∈ L.image := by
  refine ⟨f*s, fun y => ?_⟩
  by_cases hy : y ∈ U
  · exact (hs y hy).mul (Eventually.of_forall hrs.soft)
  refine draw_zero.congr ((hrs.off hy).mono fun _ hz => by simp [hz]) ?_
  filter_upwards [hrs.off hy,barr_ev_zero (hol_congr hol_const (hrs.off hy).symm)] with z hz h
  simp [hz,h]

variable [CompactSpace S]

lemma Bell.zero_atPt (b : L.Bell) (hτ : b.tau = 0) (hs : L.Mero s x) :
    b.atPt x s = 0 := by
  rw [b.residue (chart x) hs,hτ,mul_zero,map_zero]

lemma Bell.mute (b : L.Bell) (hτ : b.tau = 0) (d : L.Desk c e)
    (ha : ∀ x, L.Clean a x) (hsup : tsupport a ⊆ c '' ball 0 1) :
    b.test a = 0 := by
  obtain ⟨s,hs,-⟩ := d.solve ha
  let U := c '' ball 0 4
  obtain ⟨r,hr,h1⟩ : ∃ r, Cut U r ∧ ∀ y ∈ c '' closedBall 0 2, r =ᶠ[𝓝 y] 1 :=
    cutoff
      ((isCompact_closedBall ..).image_of_continuousOn
        (c.continuousOn.mono (fun _ hz =>
          d.mem ((mem_closedBall_zero_iff.mp hz).trans (by norm_num))))).isClosed
      (c.isOpen_image_of_subset_source isOpen_ball fun _ hz =>
        d.mem ((mem_ball_zero_iff.mp hz).le.trans (by norm_num)))
      (image_mono (closedBall_subset_ball (by norm_num)))
  have dz {z : ℂ} (hz : z ∈ ball 0 4) : ‖z‖ < 5 :=
    (mem_ball_zero_iff.mp hz).trans (by norm_num)
  have hz6 {z : ℂ} (hz : ‖z‖ < 5) : ‖z‖ ≤ 6 := hz.le.trans (by norm_num)
  have cra : r * a = a := by
    funext y
    by_cases hy : a y = 0
    · simp [hy]
    obtain ⟨z,hz,rfl⟩ := hsup (subset_closure hy)
    simp [(h1 _ ⟨_,mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hz).le.trans (by norm_num)),rfl⟩).eq_of_nhds]
  have bm : b.test a = -b.test (barr r * s) := by
    rw [eq_neg_iff_add_eq_zero,← map_add]
    apply b.spec.kill
    rw [← cra]
    exact image_cut hr (by rintro _ ⟨_,hz,rfl⟩; exact hs _ (dz hz))
  obtain ⟨C,hC,hb⟩ := carrier_bound hr (L := L) (e := e)
    (by rintro _ ⟨_,hz,rfl⟩; exact d.frame (hz6 (dz hz)))
  let g := (s/e) ∘ c
  have hg : AnalyticOnNhd ℂ g (hoop 1 5) := by
    intro z hz
    have hz' := hz6 hz.2
    unfold g
    rw [← (d.frame hz').read c (d.mem hz')]
    refine ((hs z hz.2).right (notMem_tsupport_iff_eventuallyEq.mp (fun h => ?_))).regular
    obtain ⟨w,hw,he⟩ := hsup h
    have he' := mem_ball_zero_iff.mp hw
    have hw' := d.mem (he'.le.trans (by norm_num))
    exact hz.1.asymm ((c.injOn hw' (d.mem hz') he) ▸ he')
  -- Approximate g on the compact where it's tested.
  let K := c.symm '' tsupport (barr r)
  have carr := barr_carrier hr
  have hK : IsCompact K := (isClosed_tsupport _).isCompact.image_of_continuousOn
    (c.symm.continuousOn.mono (carr.trans
      (by rintro _ ⟨_,hz,rfl⟩; exact c.map_source (d.mem (hz6 (dz hz))))))
  have hK' : K ⊆ hoop 1 5 := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := carr hy
    rw [c.left_inv (d.mem (hz6 (dz hz)))]
    refine ⟨lt_of_not_ge (fun hn => barr_out (h1 _ ?_) hy), dz hz⟩
    exact ⟨_,mem_closedBall_zero_iff.mpr (hn.trans (by norm_num)),rfl⟩
  rw [bm,neg_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨v,hv0,hv,hvg⟩ := hoop_approx (by norm_num) (by norm_num) hg hK hK' (div_pos he hC)
  let t := (v ∘ c.symm) * e
  have ht0 : L.Mero t (c 0) :=
    (bare_comp (by rw [c.left_inv d.zero]; exact hv0) (c.hol_symm (c.map_source d.zero))).mul
      (d.frame (by norm_num : ‖(0:ℂ)‖ ≤ 6)).1.mero
  have ht : b.test (barr r * t) = 0 := by
    rw [← b.via_cut hr (h1 _ ⟨0,by norm_num,rfl⟩)]
    · exact b.zero_atPt hτ ht0
    rintro _ ⟨z,hz,rfl⟩ hn
    have hm := d.mem (hz6 (dz hz))
    exact (d.frame (hz6 (dz hz))).1.mul ((holAt_iff_analyticAt.mpr
      (hv _ (by rw [c.left_inv hm]; exact ne_of_apply_ne c hn))).comp _
        (c.hol_symm (c.map_source hm)))
  rw [← sub_zero (b.test _), ← ht, ← map_sub, ← mul_sub]
  refine b.spec.bound he.le (fun y => (carrier_size hC.le (div_pos he hC).le (hb y) ?_).trans ?_)
  · intro hy
    obtain ⟨z,hz,rfl⟩ := carr (subset_closure hy)
    have hl := c.left_inv (d.mem (hz6 (dz hz)))
    refine ⟨_,hvg z ⟨_,subset_closure hy,hl⟩,?_⟩
    have hn := (d.frame (hz6 (dz hz))).2
    simp only [t,g,Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,hl]
    rw [mul_sub,mul_div_cancel₀ _ hn,mul_comm]
  · exact le_of_eq (mul_div_cancel₀ _ hC.ne')

lemma Bell.zero_test (b : L.Bell) (hτ : b.tau = 0) (ha : ∀ x, L.Clean a x) :
    b.test a = 0 := by
  choose c e d h0 using exists_desk L
  obtain ⟨v,ρ,hρ,h1⟩ := cuts (fun x => (c x).isOpen_image_of_subset_source
    (isOpen_ball (x := 0) (ε := 1))
    (fun _ hz => (d x).mem ((mem_ball_zero_iff.mp hz).le.trans (by norm_num))))
    (fun x => ⟨x,0,by simp,h0 x⟩)
  rw [← one_mul a,← h1,Finset.sum_mul,map_sum]
  exact Finset.sum_eq_zero fun i _ => b.mute hτ (d i)
    (fun x => (ha x).mul ((hρ i).soft x))
    (tsupport_mul_subset_left.trans (hρ i).within)

/-- Vanishing of H⁰. -/
def NoGlobalSections (L : Line S) : Prop := ∀ s, (∀ x, L.Regular s x) → s = 0

lemma Dual.clear (d : L.Dual M) (h : M.NoGlobalSections) : L.Clear := by
  intro a ha
  by_contra hn
  obtain ⟨b,hb⟩ := separate_bell ha hn
  exact hb (b.zero_test (h _ (b.tau_reg d)) ha)

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
