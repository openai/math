module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keen
import OAI.NumberTheory.Langlands.Fr.Clear
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic

/-!
# Arch error by near-id transport followed by changing the message
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Traj Compression Period Real Digit EN ArithmeticIntersections.Meters
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem near {σ q : ℝ} (hs : 0 < σ) {g : GL ι ℝ} (hg : ‖g.val - 1‖ ≤ q)
    (x : V ι) :
    ‖scaled (fun _ ↦ σ) (lin g x - x)‖ ≤ (q / σ) * ‖x‖ := by
  have he (y : V ι) : scaled (fun _ ↦ σ) y = σ⁻¹ • y := by
    ext; exact div_eq_inv_mul ..
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := Matrix.linfty_opNorm_mulVec (g.val - 1) x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hg (by positivity))

private theorem is_near {σ q : ℝ} (hs : 0 < σ) {g : GL ι ℝ} (hg : ‖g.val - 1‖ ≤ q) :
    NearId (fun _ ↦ σ) (lin g) q := by
  intro x
  apply (near hs hg x).trans
  have he : scaled (fun _ ↦ σ) x = σ⁻¹ • x := by ext; exact div_eq_inv_mul ..
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_inv, mul_assoc]


variable [RealAPI] {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H}
  {w : ℝ} {M : Lab finiteKit} {z : Msg ι Unit M}

private theorem restore {t} (ht : 0 ≤ t) (hp : IsProbe H t M (extract t))
    (hm : ShellMoves P w z)
    {T : Traj p ι} (hx : StepOn T.M (slit p)) (g : GL ι ℝ) {q : ℝ}
    (hq : (FinLaw.unif M).expect
      (fun i ↦ ‖scaled z.σ (lin g (z.m i).1 - (z.m i).1)‖) ≤ q) :
    dist (played P z T.Λ T.M t)
      (played P (z.push (lin g) (.refl Unit)) T.Λ T.M t) ≤
        realC * dimCost ι * q ^ (1/3:ℝ) * t * √w := by
  obtain ⟨n, hb⟩ := (Fr.eventually_bounds 1 hx t).exists
  obtain ⟨E, he, hb⟩ : ∃ E : Env p ι, E.Λ = T.Λ ∧ Fr.Bounds E.g E.b T.M t :=
    ⟨⟨_,_,_⟩, rfl, hb⟩
  rw [← he, hm.played_eq E hm.valid_msg ht hb,
    hm.played_eq E (hm.valid_msg.push _ _) ht hb]
  exact (RealAPI.laws.2 (hm.ok E hm.valid_msg ht hb) hp).message
    (z.push (lin g) (.refl Unit)) rfl rfl (fun _ ↦ rfl) hq

private theorem warped {B r : ℝ} (hb : 1 ≤ B) (hf : z.Focus B r)
    {t} (ht : 0 ≤ t) (hp : IsProbe H t M (extract t))
    (hm : ShellMoves P w z)
    {T T' : Traj p ι} (hx : StepOn T.M (slit p)) (hy : StepOn T'.M (slit p))
    {g} (hs : T.See T' g t) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2)
    (hg : ‖g.val - 1‖ ≤ q ^ 3 / B * r)
    (hg' : ‖g.val - 1‖ ≤ q ^ 16) :
    dist (played P z T.Λ T.M t) (played P z T'.Λ T'.M t) ≤
      2 * (realC * dimCost ι * q * t * √w) := by
  obtain ⟨σ, hs', he, hf⟩ := hf
  have hb' : 0 < B := by positivity
  rw [two_mul]
  apply (dist_triangle _ _ _).trans
  have nearId : NearId z.σ (lin g) (q^16) := he.symm ▸ is_near hs' hg'
  have hm1 := hm.transport hx hy ht hs (by positivity)
    ((pow_le_pow_left₀ h0 h1 16).trans (by norm_num)) nearId
  have heq := pow_rpow_inv_natCast h0 (n := 16) (by decide)
  norm_num at heq
  rw [heq] at hm1
  apply add_le_add hm1
  rw [dist_comm]
  apply (restore ht hp hm hy g (q := q^3) ?_).trans
  · have heq := pow_rpow_inv_natCast h0 (n := 3) (by decide)
    norm_num at heq
    rw [heq]
  · rw [he]
    refine ((FinLaw.unif M).expect_mono (fun _ _ ↦ near hs' hg _)).trans ?_
    rw [FinLaw.expect_const_mul]
    field_simp
    linear_combination q^3 * hf

public theorem warpSharpAPI_of_extract [ShellAPI]
    (hext : ∀ {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w},
      Player P w → ∀ {t}, 0 ≤ t → ∀ M, IsProbe H t M (extract t)) : WarpSharpAPI := by
  constructor
  intro ι _ _ B
  let x := realC * dimCost ι
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le one_le_realC
    (by unfold dimCost; linarith [(Nat.cast_nonneg (α := ℝ) (Nat.card ι))])
  let δ := 1 / (2*x)
  have hd : 0 < δ := by unfold δ; positivity
  let c := min (δ^16) (δ^3 / max 1 B)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro p H P w hp M z hz r hr hf e he T T' ht ht' t htime g hs hg
  have hr0 := hr.1
  have he0 := he.1
  have he' : 0 ≤ δ * e := mul_nonneg hd.le he0
  have hds : δ * e ≤ 1 / 2 := (mul_le_of_le_one_right hd.le he.2).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  apply (warped (le_max_left 1 B) (hf.mono (le_max_right ..)) htime
    (hext hp htime _) (ShellAPI.moves hp hz) ht ht' hs he' hds ?_ ?_).trans
  · change 2 * (x * _ * _ * _) ≤ _
    unfold δ
    field_simp
    exact le_rfl
  · rw [show (δ*e)^3 / max 1 B * r = (δ^3 / max 1 B) * (e^3 * r) by ring]
    exact hg.trans (mul_le_mul (min_le_right ..) (min_le_right ..) (by positivity) (by positivity))
  · rw [mul_pow]
    exact hg.trans (mul_le_mul (min_le_left ..) (min_le_left ..) (by positivity) (by positivity))

omit [RealAPI] in
public theorem WarpSharpAPI.warpAPI (h : WarpSharpAPI) : WarpAPI := by
  constructor
  intro ι _ _ B
  obtain ⟨c, hc, h⟩ := h.warp ι B
  refine ⟨c, hc, ?_⟩
  intro _ _ _ _ hp _ _ hz r hr hf e he _ _ ht ht' _ htime _ hs hg
  apply h hp hz hr hf he ht ht' htime hs
  rw [mul_assoc] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (le_min (mul_le_of_le_one_right (by positivity) hr.2)
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he.1 he.2 (by decide)) hr.1)) hc.le)

public theorem warpAPI_of_extract [ShellAPI]
    (hext : ∀ {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w},
      Player P w → ∀ {t}, 0 ≤ t → ∀ M, IsProbe H t M (extract t)) : WarpAPI :=
  (warpSharpAPI_of_extract hext).warpAPI

end OAI.NumberTheory.Langlands.LatticeModifications
