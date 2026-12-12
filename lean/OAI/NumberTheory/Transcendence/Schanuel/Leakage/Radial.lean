module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData
import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Disk operations on stacked evaluations

Two finite-dimensional analytic moves for Leakage calibration.
The hypotheses require just a calm row (analytic and sup norm at most one).
Each constructs a disk whose boundary consists of simultaneous evaluations on
the outer circle, up to unitary transformations.

* `Calm.extract`: extract a jet at disk center.
* `Calm.compress`: reach simultaneous evaluations on the inner disk
  at disk center, gaining a Schwarz factor on the high rows.

Start with radial samples f(tzⱼ). Mix by unitary U, rowwise divide
by powers of t. For extraction U is Fourier, z are roots of unity.
For compression z arbitrary, chosen so r zⱼ are the desired evaluation
points (r = exp(-H)). Gram–Schmidt on vectors of powers yields a
triangular moment rule; divide out powers J on high rows i ≥ J.

Compression also bends each radial line in high jets so that boundary
values depend only on unit-circle samples. Replace zⱼ by
`sandwich zⱼ (u t)`, where u is a Blaschke product vanishing
to very high order at zero and also at r. Then the sifted matrix changes by
a removable correction (`analytic_bend`). Finally recenter at r.
-/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

variable {d : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

structure Lens (f : ℂ → ModeRow Z d) (B : ℂ → ModeMat Z d) : Prop where
  analytic : AnalyticOnNhd ℂ B (closedBall 0 1)
  norm_le : ∀ w, ‖w‖ ≤ 1 → ‖B w‖ ≤ Real.sqrt d
  boundary : ∀ w, ‖w‖ = 1 → ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) ∧
    ∃ U ∈ unitaryGroup (Fin d) ℂ, B w = (U ⊗ₖ 1) * rows (fun j => f (z j))

variable {f : ℂ → ModeRow Z d}

lemma analytic_disk_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℂ → E} (hu : AnalyticOnNhd ℂ u (closedBall 0 1))
    {b : ℝ} (h : ∀ w, ‖w‖ = 1 → ‖u w‖ ≤ b) :
    ∀ w, ‖w‖ ≤ 1 → ‖u w‖ ≤ b := by
  intro w hw
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x := (0:ℂ)) (r := 1)) (DifferentiableOn.diffContOnCl ?_) ?_ ?_
  · rw [isClosed_closedBall.closure_eq]
    exact hu.differentiableOn
  · rw [frontier_closedBall _ one_ne_zero]
    exact fun w hw => h _ (mem_sphere_zero_iff_norm.mp hw)
  · simpa [isClosed_closedBall.closure_eq] using hw

private lemma Lens.of_rim (hf : Calm f) {B : ℂ → ModeMat Z d}
    (ha : AnalyticOnNhd ℂ B (closedBall 0 1))
    (rim : ∀ w, ‖w‖ = 1 → ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) ∧
      ∃ U ∈ unitaryGroup (Fin d) ℂ, B w = (U ⊗ₖ 1) * rows (fun j => f (z j))) :
    Lens f B := by
  refine ⟨ha, analytic_disk_bound ha ?_, rim⟩
  intro w hw
  obtain ⟨z, hz, U, hU, h⟩ := rim w hw
  have hu : ‖U‖ ≤ 1 := by
    rw [← Matrix.one_mul U, CStarRing.norm_mul_mem_unitary 1 hU]
    exact l2_opNorm_one_le
  have hm : ‖U ⊗ₖ (1 : Matrix Z Z ℂ)‖ ≤ 1 := by
    rw [l2_opNorm_kronecker]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      l2_opNorm_one_le
  rw [h]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans
    (by simpa using norm_rows zero_le_one fun j => hf.norm_le _ (hz j).le))

private lemma diag_unitary {c : Fin d → ℂ} (h : ∀ i, ‖c i‖ = 1) :
    diagonal c ∈ unitaryGroup (Fin d) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [diagonal_mul, star_apply, diagonal_apply, one_apply]
  rcases eq_or_ne i j with rfl | hne
  · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  · simp [hne, Ne.symm hne]

private lemma Lens.of_powers (hf : Calm f) {B : ℂ → ModeMat Z d}
    (ha : AnalyticOnNhd ℂ B (closedBall 0 1))
    {U : Matrix (Fin d) (Fin d) ℂ} (hu : U ∈ unitaryGroup (Fin d) ℂ) (ord : Fin d → ℕ)
    (rim : ∀ w, ‖w‖ = 1 → ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) ∧
      B w = (diagonal (fun i => (w ^ ord i)⁻¹) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (z j)))) :
    Lens f B := by
  apply Lens.of_rim hf ha
  intro w hw
  obtain ⟨z, hz, h⟩ := rim w hw
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul] at h
  exact ⟨z, hz, _, mul_mem (diag_unitary (by intro; simp [hw])) hu, h⟩

open Window in
private lemma dft_moment (i k : Fin d) :
    (∑ j, dft d i j * (sample j : ℂ) ^ k.val) = if i = k then (Real.sqrt d : ℂ) else 0 := by
  have hd := i.pos
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt d ≠ 0 by positivity)
  have h := congrArg (fun M => M i k) (dft_mul_conjTranspose d)
  simp only [mul_apply, dft_conjTranspose_apply, ← mul_div_assoc, ← Finset.sum_div,
    one_apply] at h
  rw [(div_eq_iff hs).mp h]
  simp

open Window in
theorem Calm.extract (hf : Calm f) :
    ∃ B, Lens f B ∧ B 0 = (Real.sqrt d : ℂ) • jet d f := by
  let z : Fin d → ℂ := fun j => ↑(sample j)
  refine ⟨sift f z (dft d) Fin.val, ?_, ?_⟩
  · apply Lens.of_powers hf _ (mem_unitaryGroup_iff.mpr (dft_mul_conjTranspose d)) Fin.val
    · intro w hw
      have hw0 := norm_ne_zero_iff.mp (hw.symm ▸ one_ne_zero)
      exact ⟨fun j => w * z j, by simp [z, hw], sift_ne hw0 ..⟩
    · apply analytic_sift zero_le_one hf.analytic (by simp [z])
      intro i k hk
      have hk' := hk.trans i.isLt
      have hne : i ≠ (⟨k, hk'⟩ : Fin d) := Fin.ne_of_val_ne (Ne.symm hk.ne)
      simpa only [ite_eq_right hne] using dft_moment i ⟨k, hk'⟩
  · ext ⟨i,a⟩ b
    rw [sift_zero (hf.analytic 0 (by simp))]
    simp [z, dft_moment, jet_apply]

open InnerProductSpace in
private lemma triangular (z : Fin d → ℂ) :
    ∃ U ∈ unitaryGroup (Fin d) ℂ,
      ∀ i (k : ℕ), k < i.val → (∑ j, U i j * z j ^ k) = 0 := by
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by simp
  let v : Fin d → EuclideanSpace ℂ (Fin d) :=
    fun k => WithLp.toLp 2 fun j => z j ^ k.val
  let b := gramSchmidtOrthonormalBasis h v
  refine ⟨Matrix.of (fun i j => star (b i j)), mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i k
    simp only [mul_apply, of_apply, star_apply, star_star, one_apply]
    simpa [PiLp.inner_apply, mul_comm] using (orthonormal_iff_ite.mp b.orthonormal i k)
  · intro i k hk
    have hk' : (⟨k, hk.trans i.isLt⟩ : Fin d) < i := hk
    have : inner ℂ (b i) (v ⟨k, hk.trans i.isLt⟩) = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular h v hk'
    simpa [PiLp.inner_apply, mul_comm, v] using this

local notation "𝔻" => closedBall (0:ℂ) 1

/-- Removable correction when bending the radial path in a high jet. -/
private lemma analytic_bend {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ × ℂ → E} (hg : AnalyticOnNhd ℂ g (𝔻 ×ˢ 𝔻)) {k : ℕ}
    {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u 𝔻)
    (ub : ∀ t ∈ 𝔻, ‖u t‖ ≤ ‖t‖ ^ (k+1)) :
    AnalyticOnNhd ℂ (fun t => (t ^ k)⁻¹ • (g (t, u t) - g (t, 0))) 𝔻 := by
  have h0 : 0 ∈ 𝔻 := by simp
  have u0 : u 0 = 0 := by simpa using ub 0 h0
  have uD : MapsTo u 𝔻 𝔻 := by
    intro t ht
    exact mem_closedBall_zero_iff.mpr
      ((ub t ht).trans (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp ht)))
  have he : ∀ z ∈ 𝔻, z ≠ 0 →
      AnalyticAt ℂ (fun t => (t ^ k)⁻¹ • (g (t, u t) - g (t, 0))) z := by
    intro z hz hn
    apply ((analyticAt_id.pow k).inv (pow_ne_zero k hn)).smul
    apply AnalyticAt.sub
    · exact (hg _ ⟨hz, uD hz⟩).comp (analyticAt_id.prod (hu _ hz))
    · exact (hg _ ⟨hz, h0⟩).comp (analyticAt_id.prod analyticAt_const)
  intro z hz
  rcases ne_or_eq z 0 with h | rfl
  · exact he _ hz h
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 one_pos),
      self_mem_nhdsWithin] with z hz hn
    exact (he z hz hn).differentiableAt
  rw [ContinuousAt, u0, sub_self, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨K, s, hs, hK⟩ := (hg (0,0) ⟨h0,h0⟩).contDiffAt.exists_lipschitzOnWith
  have hlim : Tendsto (fun t => (t,u t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds (by simpa [ContinuousAt, u0] using (hu 0 h0).continuousAt)
  have hzlim : Tendsto (fun t : ℂ => (t, (0:ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hb : Tendsto (fun t : ℂ => K * ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds (x := (K : ℝ)) |>.mul (show Tendsto id (𝓝 0) (𝓝 (0:ℂ)) from tendsto_id).norm
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [closedBall_mem_nhds 0 one_pos, hlim hs, hzlim hs] with t ht h h'
  have hl := hK.dist_le_mul (t,u t) h (t,0) h'
  simp only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)] at hl
  rcases eq_or_ne t 0 with rfl | hn
  · simp [u0]
  rw [norm_smul, norm_inv, norm_pow, ← dist_eq_norm, inv_mul_le_iff₀ (by positivity)]
  refine hl.trans ?_
  rw [mul_left_comm, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (ub t ht) (by positivity)

private abbrev Out (Z : Type) (c : Fin d → ℂ) [DecidableEq Z] : ModeMat Z d :=
  diagonal c ⊗ₖ (1 : Matrix Z Z ℂ)

private lemma out_entry (c : Fin d → ℂ) (M : ModeMat Z d) (a b) :
    (Out Z c * M) a b = c a.1 * M a b := by
  rcases a with ⟨i,a⟩
  have hm : M = rows (fun j => M.submatrix (Prod.mk j) id) := rfl
  nth_rw 1 [hm]
  simp [Out, diag_rows, rows_apply]

/-- Start on any radii; map the boundary circles to unit, jointly. -/
private theorem lens_bend (hf : Calm f)
    {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1)
    {r : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0)
    {U : Matrix (Fin d) (Fin d) ℂ} (hu : U ∈ unitaryGroup (Fin d) ℂ)
    (ord : Fin d → ℕ) (lo : ∀ i, ord i ≤ d)
    (mom : ∀ i (k : ℕ), k < ord i → (∑ j, U i j * z j ^ k) = 0) :
    ∃ B, Lens f B ∧
      (diagonal (fun i => r ^ ord i) ⊗ₖ (1 : Matrix Z Z ℂ)) * B r =
        (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (r * z j)) := by
  have hr' := mem_ball_zero_iff.mpr hr
  let u : ℂ → ℂ := fun t => t ^ (d+1) * discSwap r t
  have ua : AnalyticOnNhd ℂ u 𝔻 :=
    (analyticOnNhd_id.pow _).mul (discSwap.analytic hr')
  have ub (i) (t : ℂ) (ht : t ∈ 𝔻) : ‖u t‖ ≤ ‖t‖ ^ (ord i + 1) := by
    unfold u
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (by positivity)
      (mem_closedBall_zero_iff.mp (discSwap.maps_closedBall hr' ht))).trans ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) (mem_closedBall_zero_iff.mp ht) (Nat.add_le_add_right (lo i) _)
  let g : ℂ × ℂ → ModeMat Z d := fun p =>
    (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (p.1 * sandwich (z j) p.2))
  have g0 (t : ℂ) :
      g (t, 0) = (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (t * z j)) := by
    simp [g, sandwich_zero]
  have ga : AnalyticOnNhd ℂ g (𝔻 ×ˢ 𝔻) := by
    apply analyticOnNhd_const.mul
    apply analytic_rows
    intro j
    apply hf.analytic.comp (f := fun p : ℂ × ℂ => p.1 * sandwich (z j) p.2)
    · exact fun p hp => analyticAt_fst.mul ((sandwich_analytic _ _ hp.2).comp analyticAt_snd)
    · intro p hp
      exact mem_closedBall_zero_iff.mpr (norm_rad
        (sandwich_le (hz j) (mem_closedBall_zero_iff.mp hp.2))
        (mem_closedBall_zero_iff.mp hp.1))
  let D (t : ℂ) := Out Z (fun i => (t ^ ord i)⁻¹)
  let B (t : ℂ) := sift f z U ord t + D t * (g (t, u t) - g (t, 0))
  have ba : AnalyticOnNhd ℂ B 𝔻 := by
    apply (analytic_sift zero_le_one hf.analytic hz mom).add
    refine analyticOnNhd_l2.mpr fun a b => ?_
    simp only [D, out_entry, Matrix.sub_apply]
    exact analytic_bend (analyticOnNhd_l2.mp ga a b) ua (ub a.1)
  have be (t : ℂ) (ht : t ≠ 0) : B t = D t * g (t, u t) := by
    have s : sift f z U ord t = D t * g (t, 0) := by rw [g0]; exact sift_ne ht ..
    unfold B
    rw [s, ← mul_add, add_sub_cancel]
  refine ⟨B, Lens.of_powers hf ba hu ord ?_, ?_⟩
  · intro t ht
    have hut : ‖u t‖ = 1 := by
      have hb := discSwap.maps_sphere hr' (mem_sphere_zero_iff_norm.mpr ht)
      simp [u, ht, mem_sphere_zero_iff_norm.mp hb]
    exact ⟨fun j => t * sandwich (z j) (u t), fun j => by
      rw [norm_mul, ht, sandwich_norm (hz j) hut, one_mul],
      be t (norm_ne_zero_iff.mp (ht.symm ▸ one_ne_zero))⟩
  · rw [be r hr0, show u r = 0 by simp [u], ← g0]
    ext a b
    change (Out (d := d) Z _ * (Out (d := d) Z _ * g (r, 0))) a b = _
    rw [out_entry, out_entry, mul_inv_cancel_left₀ (pow_ne_zero _ hr0)]

/-- Recenter at any interior point. -/
lemma Lens.recenter {B : ℂ → ModeMat Z d} (h : Lens f B)
    {r : ℂ} (hr : ‖r‖ < 1) :
    ∃ B', Lens f B' ∧ B' 0 = B r := by
  have hr' := mem_ball_zero_iff.mpr hr
  refine ⟨B ∘ discSwap r, ⟨h.analytic.comp (discSwap.analytic hr')
    (discSwap.maps_closedBall hr'), ?_, ?_⟩, by simp⟩
  · intro w hw
    exact h.norm_le _ (mem_closedBall_zero_iff.mp
      (discSwap.maps_closedBall hr' (mem_closedBall_zero_iff.mpr hw)))
  · intro w hw
    exact h.boundary _ (mem_sphere_zero_iff_norm.mp
      (discSwap.maps_sphere hr' (mem_sphere_zero_iff_norm.mpr hw)))

/-- Simultaneous Schwarz gain on all but a prescribed number of rows,
with unit-circle boundary data. -/
theorem Calm.compress (hf : Calm f) {H : ℝ} (hH : 0 < H) (J : ℕ)
    {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ ≤ exp (-H)) :
    ∃ B, Lens f B ∧ ∃ U ∈ unitaryGroup (Fin d) ℂ,
      (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (z j)) =
        (diagonal (fun i : Fin d => if i.val < J then (1 : ℂ) else ↑(exp (-(J * H))))
          ⊗ₖ (1 : Matrix Z Z ℂ)) * B 0 := by
  let r : ℂ := ↑(exp (-H))
  have nr : ‖r‖ = exp (-H) := by simp only [r, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hr : ‖r‖ < 1 := by rwa [nr, Real.exp_lt_one_iff, neg_lt_zero]
  have hr0 : r ≠ 0 := by simp [r]
  let y := fun j => r⁻¹ * z j
  have hy : ∀ j, ‖y j‖ ≤ 1 := by
    intro j
    unfold y
    rw [norm_mul, norm_inv, nr, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact hz j
  obtain ⟨U, hu, t⟩ := triangular y
  let ord (i : Fin d) := if i.val < J then 0 else J
  have lo (i) : ord i ≤ i.val := by unfold ord; split <;> omega
  obtain ⟨B, h, e⟩ := lens_bend hf hy hr hr0 hu ord
    (fun i => (lo i).trans i.isLt.le) (fun i k hk => t i k (hk.trans_le (lo i)))
  obtain ⟨B', h', e'⟩ := h.recenter hr
  refine ⟨B', h', U, hu, ?_⟩
  have er (i : Fin d) : r ^ ord i = if i.val < J then 1 else ↑(exp (-(J * H))) := by
    unfold ord
    split
    · exact pow_zero _
    · rw [← mul_neg, Real.exp_nat_mul, Complex.ofReal_pow]
  simp only [er, y, mul_inv_cancel_left₀ hr0] at e
  rw [e', e]

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
