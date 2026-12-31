module

public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Change
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Fixed message: uniform error control through arbitrary durations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tremolo


open Real Filter Topology Compression EN Digit Period Matrix ArithmeticIntersections.Meters
open scoped Matrix.Norms.Operator

/-- Read compression as a compatible extract observable. -/
class Restore : Prop where
  restore {ι : Type} [Fintype ι] {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {z : Msg ι Unit M} {J : Mark ι Unit D} {T : ℝ} {x : State H D.lab}
    (h : OK 1 z J T x) :
    RealLaws realC 1 z J T x (extract T)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Nat.Primes} {H : Geo finiteKit} {M : Lab finiteKit}
  {z : Msg ι Unit M} {P : PhysicalModel p H}

private lemma near (hz : z.Valid) {d : ℝ} {g : GL ι ℝ} (hd : ‖g.val - 1‖ ≤ d) :
    NearId z.σ (lin g) (‖z.σ⁻¹‖ * d * ‖z.σ‖) := by
  intro x
  have A : ‖lin g x - x‖ ≤ d * ‖x‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hd (norm_nonneg x))
    have e := linfty_opNorm_mulVec (g.val - 1) x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at e
    exact e
  have B : ‖x‖ ≤ ‖z.σ‖ * ‖scaled z.σ x‖ := by
    have : z.σ * scaled z.σ x = x := by
      funext i
      exact mul_div_cancel₀ _ (hz.pos i).ne'
    exact le_trans (le_of_eq (congrArg norm this.symm)) (norm_mul_le ..)
  have sc (y : V ι) : scaled z.σ y = z.σ⁻¹ * y := by
    funext i
    exact div_eq_inv_mul ..
  rw [sc]
  apply (norm_mul_le ..).trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (A.trans (mul_le_mul_of_nonneg_left B ((norm_nonneg _).trans hd))) (norm_nonneg _)

private def spanCost (z : Msg ι Unit M) : ℝ :=
  (FinLaw.unif M).expect fun v => ‖scaled z.σ (z.m v).1‖

variable [Restore] [ShellAPI]

private lemma unpush (hv : Player P 1) (hz : z.Valid) {T : Traj p ι}
    {t} (ht : 0 ≤ t) (hs : StepOn T.M (slit p)) {g : GL ι ℝ} {d : ℝ}
    (hg : NearId z.σ (lin g) d) :
    dist (played P z T.Λ T.M t) (played P (z.push (lin g) (.refl Unit)) T.Λ T.M t) ≤
      realC * dimCost ι * (d * spanCost z) ^ (1/3:ℝ) * t := by
  let z' := z.push (lin g) (.refl Unit)
  have hz' : z'.Valid := ⟨hz.pos,hz.fair⟩
  have mean : (FinLaw.unif M).expect (fun v => ‖scaled z.σ ((z'.m v).1 - (z.m v).1)‖) ≤
      d * spanCost z := by
    rw [spanCost,← FinLaw.expect_const_mul]
    exact FinLaw.expect_mono _ fun v _ => hg _
  obtain ⟨_,g₀,b₀,b,_⟩ := Traj.exists_test hs t
  let E : Traj.Env p ι := ⟨T.Λ,g₀,b₀⟩
  have k := (hv.moves hz).toPlayLaws
  change dist (played P z E.Λ _ _) (played P z' E.Λ _ _) ≤ _
  rw [k.played_eq E hz ht b, k.played_eq E hz' ht b]
  have e := (Restore.restore (k.ok E hz ht b)).message z' rfl rfl
    (fun _ => Subsingleton.elim ..) mean
  rw [Real.sqrt_one,mul_one] at e
  exact e

theorem temper (hv : Player P 1) (hz : z.Valid) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {T T' : Traj p ι}, StepOn T.M (slit p) → StepOn T'.M (slit p) →
      T.Change T' δ → ∀ {t}, 0 ≤ t →
      dist (played P z T.Λ T.M t) (played P z T'.Λ T'.M t) ≤ ε * t := by
  let amp (d : ℝ) := ‖z.σ⁻¹‖ * d * ‖z.σ‖
  let transport (d : ℝ) := realC * dimCost ι * amp d ^ (1/16:ℝ)
  let undo (d : ℝ) := realC * dimCost ι * (amp d * spanCost z) ^ (1/3:ℝ)
  let cost (d : ℝ) := √d + (transport d + undo d) + √d
  have a : Continuous amp := by fun_prop
  have c : Continuous cost := by fun_prop (disch := positivity)
  have ac : amp 0 < 1/2 := by simp [amp]
  have cc : cost 0 < ε := by simpa [cost,transport,undo,amp] using he
  obtain ⟨δ,pos,ad,cd⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (((a.tendsto 0).eventually (gt_mem_nhds ac)).filter_mono nhdsWithin_le_nhds |>.and
      (((c.tendsto 0).eventually (gt_mem_nhds cc)).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < δ at pos
  refine ⟨δ,pos,?_⟩
  intro T T' hs hs' h t ht
  apply le_trans _ (mul_le_mul_of_nonneg_right cd.le ht)
  obtain ⟨N,hn,left,right,lo,hi⟩ := h.strip
  have k := hv.moves hz
  have side (R : Traj p ι) (st : StepOn R.M (slit p)) (sub : Fr.SubTo t N R.M)
      (le : Fr.height N ≤ Fr.height R.M + δ) :
      dist (played P z R.Λ N t) (played P z R.Λ R.M t) ≤ √δ * t := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (k.dist_played_of_subTo R.Λ hz hn st ht sub).trans ?_
    rw [mul_one,mul_pow,sq_sqrt pos.le,mul_comm δ]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
  unfold cost
  rw [add_mul,add_mul,add_mul]
  apply (dist_triangle _ (played P z T'.Λ N t) _).trans
  apply add_le_add _ (side T' hs' (right t) hi)
  apply (dist_triangle _ (played P z T.Λ N t) _).trans
  rw [dist_comm (played P z T.Λ T.M t)]
  apply add_le_add (side T hs (left t) lo)
  let g := T.Λ.trans T'.Λ 1
  let X : Traj p ι := ⟨T.Λ,N⟩
  let Y : Traj p ι := ⟨T'.Λ,N⟩
  have see : X.See Y g t := by
    have w := Traj.Warp.refl X t
    refine ⟨1,⟨?_,w.sub,w.sup⟩,rfl⟩
    intro q inst hq
    change _ = lat (T'.Λ.fin q)
    rw [← h.fin]
    exact w.away q hq
  have ng : NearId z.σ (lin g) (amp δ) := near hz h.trans
  have tr := k.transport hn hn ht see (show 0 ≤ amp δ by unfold amp; positivity) ad.le ng
  rw [Real.sqrt_one, mul_one] at tr
  refine (dist_triangle _ _ _).trans (add_le_add tr ?_)
  rw [dist_comm]
  exact unpush hv hz (T := Y) ht hn ng
end OAI.NumberTheory.Langlands.LatticeModifications.Tremolo
