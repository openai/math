module

public import OAI.NumberTheory.Langlands.Recording.SP.Correction
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.BinStep

/-!
# Rounding prior to palette correction
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP
open scoped BigOperators
universe u

open Score Filter _root_.Topology

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S] {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} {F : Score (Sb (bipro X))}

private theorem approx (hf : F.InRange (-1) 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ G, G.FiniteStep ∧ G.InRange (-1) 1 ∧ F.nd2 G ≤ δ := by
  have lim : Tendsto (fun n => (F.binStep n).nd2 F) atTop (𝓝 0) := by
    simpa [nd2] using (F.tendsto_d2_binStep hf.l2).div_const
      √(rk (⊤ : Sb (bipro X)))
  obtain ⟨n,h,h'⟩ := ((eventually_ge_atTop 1).and (lim.eventually (gt_mem_nhds hd))).exists
  refine ⟨_, F.finiteStep_binStep n, (hf.map _ (monotone_roundDown n)).mono ?_ ?_,
    (nd2_comm ..).le.trans (Set.mem_Iio.mp h').le⟩
  · rw [roundDown_ge_iff]
    refine le_sup_of_le_right ?_
    have e : (⌈(-1:ℝ) * (n+1)⌉ : ℝ) = -1 * (n+1) :=
      by exact_mod_cast (congrArg (fun x : ℤ => (x:ℝ)) (Int.ceil_intCast (-1 * (n+1))))
    rw [e,mul_div_cancel_right₀ _ (by positivity)]
    exact le_min (by linarith) le_rfl
  · exact (roundDown_tight n 1).2.trans (max_le (by linarith) (min_le_right ..))


omit [DecidableEq I] in
private theorem bit_le {G : Score (Sb (bipro X))}
    (p : S → Perm I) (hf : F.L2) (hg : G.L2) :
    bitCost G p ≤ bitCost F p + 2 * F.nd2 G := by
  let w := wire X (fun s => bit (p s))
  let A := F.diag (I → Bool)
  let B := G.diag (I → Bool)
  have a : A.L2 := hf.mapScore _
  have b : B.L2 := hg.mapScore _
  have a' : (w.score A).L2 := a.mapScore _
  have b' : (w.score B).L2 := b.mapScore _
  have e : A.nd2 B = F.nd2 G := by
    apply RankHom.nd2_mapScore
    rw [copies.scale_rankHom]
    exact_mod_cast Nat.card_pos
  apply (nd2_triangle b a b').trans
  apply (add_le_add le_rfl (nd2_triangle a a' b')).trans
  rw [IsoA.nd2_score,nd2_comm B,e]
  change _ ≤ A.nd2 (w.score A) + _
  linarith

variable (p : S → Perm I)

/-- After rounding, corrected flags at Near sets stay close to the original. -/
theorem round [HasEase.{u}] (hf : F.InRange (-1) 1)
    {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∃ G, G.FiniteStep ∧ G.InRange (-1) 1 ∧ bitCost G p ≤ bitCost F p + η ∧
      ∀ {U}, Near p U F δ → ∀ {L}, 0 ≤ L → ∀ l, F.nd2 (sweep p L G U l) ≤ 5*δ := by
  obtain ⟨G,gs,hg,d⟩ := approx hf (lt_min hd (half_pos he))
  obtain ⟨d1,d2⟩ := le_min_iff.mp d
  refine ⟨G,gs,hg,(bit_le p hf.l2 hg.l2).trans (by linarith), ?_⟩
  intro U hn L hl l
  have n : Near p U G (δ + δ) := by
    obtain ⟨Z,hz,h,h'⟩ := hn
    exact ⟨Z,hz,(nd2_triangle hg.l2 hf.l2 hz).trans
      (add_le_add ((nd2_comm ..).le.trans d1) h),h'⟩
  exact (nd2_triangle hf.l2 hg.l2 (range_sweep p hl hg U l).l2).trans
    ((add_le_add d1 (near_sweep p hl hg U n l)).trans (by linarith))

end OAI.NumberTheory.Langlands.Recording.SP
