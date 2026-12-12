module

public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Basis
import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT

/-!
# Density on the boundary of analytic disks

Construct disks in a site chart whose boundary values approximate every point of
a smaller closed ball to prescribed accuracy.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Matrix Holonomy Filter Set Metric Topology

open Window in
private theorem interpolate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : ℝ}
    (nonneg : 0 ≤ R) {n} (v : Fin n → E) (b : ∀ j, ‖v j‖ ≤ R) :
    ∃ f : ℂ → E, AnalyticOnNhd ℂ f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ R) ∧ ∀ j, ∃ c : Circle, f c = v j := by
  let p (z : ℂ) (j : Fin n) := z ^ j.val / (Real.sqrt n : ℂ)
  let q (z : ℂ) := p z ᵥ* dft n
  refine ⟨fun z => ∑ j, (q z j)^2 • v j, ?_, ?_, ?_⟩
  · unfold q vecMul dotProduct p
    intro z _; fun_prop
  · intro z hz
    have eq : q z ⬝ᵥ star (q z) = p z ⬝ᵥ star (p z) := by
      unfold q
      rw [star_vecMul, ← dotProduct_mulVec, mulVec_mulVec,
        dft_mul_conjTranspose, one_mulVec]
    have eq' : ∑ j, ‖q z j‖^2 = ∑ j, ‖p z j‖^2 := by
      apply Complex.ofReal_injective
      simpa [dotProduct,Complex.mul_conj,Complex.normSq_eq_norm_sq] using eq
    have h : ∑ j, ‖q z j‖^2 ≤ 1 := by
      rw [eq']
      calc
        _ ≤ ∑ _j : Fin n, 1/(n:ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          simp only [p, norm_div, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
          gcongr; exact pow_le_one₀ (by positivity)
            (pow_le_one₀ (by positivity) (mem_closedBall_zero_iff.mp hz))
        _ ≤ 1 := by
          simp; exact mul_inv_le_one
    calc
      _ ≤ ∑ j, ‖(q z j)^2 • v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖q z j‖^2 * R := Finset.sum_le_sum fun j _ => by
        rw [norm_smul,norm_pow]; gcongr; exact b j
      _ ≤ R := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left nonneg h
  · intro j
    have e k : q (sample j) k = if j = k then 1 else 0 := by
      simpa only [q, p, mul_apply, dft_conjTranspose_apply, Matrix.one_apply, vecMul, dotProduct]
        using congrArg (fun M => M j k) (dft_conjTranspose_mul n)
    exact ⟨sample j, by simp [e, apply_ite (· ^ 2)]⟩

private theorem dense {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] (x : E) {R ε : ℝ} (nonneg : 0 ≤ R) (pos : 0 < ε) :
    ∃ (f : ℂ → E) (c : E → Circle),
      AnalyticOnNhd ℂ f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) (closedBall x R) ∧
      ∀ y ∈ closedBall x R, dist (f (c y)) y ≤ ε := by
  obtain ⟨t,incl,fin,cover⟩ := (isCompact_closedBall x R).finite_cover_balls pos
  have := fin.fintype
  let e := Fintype.equivFin t
  obtain ⟨f,a,b,hit⟩ := interpolate nonneg (fun i => (e.symm i).val - x)
    (fun i => by rw [← dist_eq_norm]; exact incl (e.symm i).property)
  have close y : ∃ c : Circle, y ∈ closedBall x R → dist (f c + x) y ≤ ε := by
    by_cases hy : y ∈ closedBall x R
    · obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp (cover hy)
      obtain ⟨c,r⟩ := hit (e ⟨z,hz⟩)
      exact ⟨c,fun _ => by
        rw [r,Equiv.symm_apply_apply,sub_add_cancel,dist_comm]; exact le_of_lt hz'⟩
    · exact ⟨1,fun h => False.elim (hy h)⟩
  choose c hc using close
  exact ⟨_,c,a.add analyticOnNhd_const,
    fun z hz => by simpa [mem_closedBall] using b z hz,hc⟩

variable {p : Pole} {ι : Type} [Fintype ι]

def SiteDisk (g : ℂ → Holonomy.Site p ι) : Prop :=
  AnalyticOnNhd ℂ (fun z => (g z).z) (closedBall 0 1) ∧
    ∀ z ∈ closedBall 0 1, ContinuousAt g z

lemma wander {I : Type} {l : Filter I} (ε : I → ℝ)
    (pos : ∀ i, 0 < ε i) (zero : Tendsto ε l (𝓝 0)) (t : Holonomy.Site p ι) :
    ∃ (g : I → ℂ → Holonomy.Site p ι) (w : I → Holonomy.Site p ι → Circle),
      (∃ K, IsCompact K ∧ ∀ i, MapsTo (g i) (closedBall 0 1) K) ∧
      (∀ i, SiteDisk (g i)) ∧
      ∀ a : I → Holonomy.Site p ι, Tendsto a l (𝓝 t) →
        Tendsto (fun i => g i (w i (a i))) l (𝓝 t) ∧
        ∀ᶠ i in l, dist (g i (w i (a i))).z (a i).z ≤ ε i := by
  obtain ⟨r,posr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp t.eventually_sees
  choose f w ana maps close using fun i => dense t.z (half_pos posr).le (pos i)
  have cont z (hz : z ∈ closedBall t.z (r/2)) : ContinuousAt t.go z :=
    (Holonomy.Site.continuousAt_go (h (closedBall_subset_closedBall
      (half_le_self posr.le) hz))).comp (x := z) (continuousAt_const.prodMk continuousAt_id)
  refine ⟨fun i => t.go ∘ f i, fun i u => w i u.z, ?_, ?_, ?_⟩
  · exact ⟨_, (isCompact_closedBall _ _).image_of_continuousOn
      (fun z hz => (cont z hz).continuousWithinAt), fun i _ hz => ⟨_, maps i hz,rfl⟩⟩
  · intro i
    refine ⟨fun z hz => (ana i z hz).congr ?_, fun z hz =>
      (cont _ (maps i hz)).comp (ana i z hz).continuousAt⟩
    have b : f i z ∈ ball t.z r := lt_of_le_of_lt (maps i hz) (half_lt_self posr)
    filter_upwards [(ana i z hz).continuousAt.eventually (isOpen_ball.eventually_mem b)]
      with u hu
    exact (Holonomy.Site.z_go (h (ball_subset_closedBall hu))).symm
  · intro a ha
    have z : Tendsto (fun i => (a i).z) l (𝓝 t.z) :=
      (Holonomy.Site.continuous_z.tendsto t).comp ha
    let v i := f i (w i (a i).z)
    have d : ∀ᶠ i in l, dist (v i) (a i).z ≤ ε i :=
      (z.eventually (closedBall_mem_nhds _ (half_pos posr))).mono fun i => close i _
    have zv : Tendsto v l (𝓝 t.z) := z.congr_dist <|
      squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (d.mono fun _ h => by rw [dist_comm]; exact h) zero
    refine ⟨?_, ?_⟩
    · change Tendsto (t.go ∘ v) _ _
      simpa only [Holonomy.Site.go_self] using (cont _ (mem_closedBall_self (half_pos posr).le)).tendsto.comp zv
    · filter_upwards [d,zv.eventually t.eventually_sees] with i hi sees
      change dist (t.go (v i)).z _ ≤ _
      rwa [Holonomy.Site.z_go sees]

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
