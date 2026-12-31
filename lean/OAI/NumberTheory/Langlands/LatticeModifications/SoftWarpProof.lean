module

public import OAI.NumberTheory.Langlands.LatticeModifications.SoftWarpAPI.SoftWarp
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
import OAI.NumberTheory.Langlands.Fr.Clear

/-! Qualitative archimedean move estimate. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Traj Compression Period EN Digit Filter Topology Real ArithmeticIntersections.Meters Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma near (σ : ι → ℝ) (h : ∀ i, 0 < σ i) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ g : GL ι ℝ in 𝓝 1, NearId σ (lin g) d := by
  let f := fun g : GL ι ℝ => ‖σ⁻¹‖ * (‖g.val - 1‖ * ‖σ‖)
  have ht : Continuous f := by unfold f; fun_prop
  have hb : f 1 < d := by simpa [f] using hd
  filter_upwards [(ht.tendsto 1).eventually (ge_mem_nhds hb)] with g hg x
  have hx : ‖x‖ ≤ ‖σ‖ * ‖scaled σ x‖ := calc
    _ = ‖σ * scaled σ x‖ := by
      congr 1; ext i; exact (mul_div_cancel₀ _ (h i).ne').symm
    _ ≤ _ := norm_mul_le _ _
  calc
    _ = ‖σ⁻¹ * ((g.val - 1) *ᵥ x)‖ := by
      rw [sub_mulVec, one_mulVec]
      congr 1; ext i
      exact div_eq_inv_mul ..
    _ ≤ ‖σ⁻¹‖ * ‖(g.val - 1) *ᵥ x‖ := norm_mul_le _ _
    _ ≤ ‖σ⁻¹‖ * (‖g.val - 1‖ * (‖σ‖ * ‖scaled σ x‖)) :=
      mul_le_mul_of_nonneg_left
        ((linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _)
    _ = f g * ‖scaled σ x‖ := by simp only [f, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)

-- Near-identity control of the changed message, using real stability.
private lemma msg [ShellAPI] [RealAPI] [ReadAPI]
    {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w}
    {M} {z z' : Msg ι Unit M}
    (hP : Player P w) (hz : z.Valid)
    (hσ : z'.σ = z.σ) (hs : z'.smooth = z.smooth)
    {h} (mean : (FinLaw.unif M).expect
      (fun v => ‖scaled z.σ ((z'.m v).1 - (z.m v).1)‖) ≤ h)
    {T : Traj p ι} (st : StepOn T.M (slit p)) {t} (ht : 0 ≤ t) :
    dist (played P z' T.Λ T.M t) (played P z T.Λ T.M t) ≤
      realC * dimCost ι * h ^ (1 / 3 : ℝ) * t * √w := by
  -- As in Shell.WarpProof's restore.
  obtain ⟨n, hb⟩ := (Fr.eventually_bounds 1 st t).exists
  obtain ⟨E, he, hb⟩ : ∃ E : Env p ι, E.Λ = T.Λ ∧ Fr.Bounds E.g E.b T.M t :=
    ⟨⟨_,_,_⟩, rfl, hb⟩
  have hz' : z'.Valid := ⟨hσ.symm ▸ hz.pos, hs.symm ▸ hz.fair⟩
  have hm := hP.moves hz
  rw [dist_comm, ← he, hm.played_eq E hz ht hb, hm.played_eq E hz' ht hb]
  exact (hm.ok E hz ht hb).y.message z' hσ hs (fun _ => rfl) mean

private lemma small (a b : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ d, 0 < d ∧ d ≤ 1 / 2 ∧
      a * d ^ (1 / 16 : ℝ) + a * (d * b) ^ (1 / 3 : ℝ) ≤ e := by
  let f (d : ℝ) := a * d ^ (1 / 16 : ℝ) + a * (d * b) ^ (1 / 3 : ℝ)
  have c : Continuous f := by unfold f; fun_prop (disch := first | positivity | right; positivity)
  have h : f 0 < e := by simpa [f] using he
  have : ∀ᶠ d in 𝓝[>] 0, 0 < d ∧ d ≤ 1 / 2 ∧ f d ≤ e :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).and
      (((eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).and
        ((c.tendsto 0).eventually (eventually_le_nhds h))).filter_mono nhdsWithin_le_nhds)
  exact this.exists

public theorem mkSoftWarp [ShellAPI] [RealAPI] [ReadAPI] : SoftWarpAPI where
  warp {ι} _ _ {p H P w M z ε} hP hz he := by
    let B := (FinLaw.unif M).expect (fun v => ‖scaled z.σ (z.m v).1‖)
    obtain ⟨d, hd, hd', le⟩ := small (realC * dimCost ι) B he
    filter_upwards [near z.σ hz.pos hd] with g hg
    intro T T' st st' t ht see
    let z' := z.push (lin g) (.refl Unit)
    have mean : (FinLaw.unif M).expect
        (fun v => ‖scaled z.σ ((z'.m v).1 - (z.m v).1)‖) ≤ d * B := by
      unfold B
      rw [← FinLaw.expect_const_mul]
      exact FinLaw.expect_mono _ fun v _ => hg (z.m v).1
    apply (dist_triangle _ (played P z' T'.Λ T'.M t) _).trans
    refine (add_le_add ((hP.moves hz).transport st st' ht see hd.le hd' hg)
      (msg (z' := z') hP hz rfl rfl mean st' ht)).trans ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le ht) (sqrt_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications
