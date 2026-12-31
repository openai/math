module

public import OAI.NumberTheory.Langlands.Law.Print.Track
public import OAI.NumberTheory.Langlands.TransverseAction

/-!
# A persistent bound gives balance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Print

open scoped Ac


open Ink Plate

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {p : Bench K → Prop} {P Q R : Bench K} {X : P.H}
  {ι κ : Type} [Fintype ι] [Fintype κ]

variable (v : Bool) {Y : K} (a : Option ι → Mor Y Y) (x : Letters ι X)

theorem overlap_score (B : K) (V : Sb (P.S X B)) :
    rk (P.S.overlap V (panelCut v a x)) =
      score v a (fun i => (P.S.right B).map (x i)) V := by
  unfold ActionA.overlap score
  rw [inf_comm]
  let F := P.S.amp P.coherent B
  change rk ((P.S.swap _ _ _).hom.push (F.sub _) ⊓ _) = _
  rw [← panelCut_push _ _ _ F (P.meas.right_exact B), ← Mor.seq_push]
  change rk (((P.S.swap X B Y).hom ≫ₐ _).push _ ⊓ _) = _
  rw [ActionA.swap_swap, Mor.aid_push]
  rfl

theorem balanced_of_always (many : Plenty K) {w δ : ℝ}
    (h : ∀ (b : BExt P P) V, score v a (b.act x) V ≤ rk V * w + δ) :
    P.S.Balanced (panelCut v a x) w δ := by
  intro B V
  change rk (P.S.overlap V (panelCut v a x)) ≤ rk V * w + δ * len K B
  rw [overlap_score]
  let F := P.S.amp P.coherent B
  let z := fun i => F.map (x i)
  change score v a z V ≤ _
  rcases ((len K).nonneg B).eq_or_lt with e|e
  · have hz : rk V = 0 := by
      apply le_antisymm _ ((len P.H).nonneg V.obj)
      refine ((len P.H).sb_mono (show V ≤ ⊤ from le_top)).trans ?_
      rw [Length.sb_top, P.meas.len_mul, ← e, mul_zero]
    exact (score_le ..).trans (by rw [hz, ← e]; simp)
  obtain ⟨C,t⟩ := many _ (inv_nonneg.mpr e.le)
  let G := P.S.amp P.coherent C
  have g : G.toAF.Scales ((len K B)⁻¹) := t ▸ P.meas.right_scales C
  let b : BExt P P := ⟨F.seq G, by
    rw [← mul_inv_cancel₀ e.ne']; exact (P.meas.right_scales B).seq g⟩
  have k : score v a (fun i => G.map (z i)) (G.sub V) ≤ (len P.H).sb (G.sub V) * w + δ :=
    h b _
  rw [map_score v a z G g, g.sb_mul, mul_assoc, inv_mul_le_iff₀ e, mul_add,
    mul_inv_cancel_left₀ e.ne', mul_comm _ δ] at k
  exact k

end OAI.NumberTheory.Langlands.Law.Print
