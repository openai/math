module

public import OAI.NumberTheory.Langlands.Law.Print.Score
import Mathlib.Tactic.LinearCombination

/-!
# Packing a pencil score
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

theorem score_le (V : Sb X) : score v a x V ≤ len K Y * rk V :=
  (rk_mono inf_le_right).trans_eq ((P.meas.right_scales Y).sb_mul _)

def bid (hy : 0 < len K Y) : Bid K ι where
  d z V := score v a z V / len K Y
  bot z := by simp [score, cyl, Sb.rk_bot]
  mono z _ _ h := div_le_div_of_nonneg_right (rk_mono
    (inf_le_inf le_rfl (AF.sub_mono _ h))) hy.le
  lip {Q} _ z {V W} h := by
    let F := Q.S.right Y
    rw [← sub_div, div_le_iff₀ hy, mul_comm _ (len K Y), mul_sub]
    let D := panelCut v a z
    have e (L) : rk (D ⊔ F.sub L) + score v a z L = rk D + len K Y * rk L :=
      (rk_sup_add_rk_inf ..).trans (congrArg _ ((Q.meas.right_scales Y).sb_mul L))
    linear_combination e W - e V + rk_mono (sup_le_sup (le_refl D) (F.sub_mono h))
  sup {Q} _ z V W := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hy.le
    unfold score cyl
    rw [← rk_sup_add_rk_inf, (Q.meas.right_exact Y).sub_sup, (Q.meas.right_exact Y).sub_inf]
    exact add_le_add (rk_mono (sup_le (inf_le_inf le_rfl le_sup_left)
      (inf_le_inf le_rfl le_sup_right))) (rk_mono (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_inf inf_le_right inf_le_right)))
  map b z V := by rw [act_score]

private theorem gap_move {C : Ac} [Abel C] [Measured C] {Z : C} (e : IsoA Z Z) (V : Sb Z) :
    gap V (e.hom.push V) = rk V - rk (V ⊓ e.hom.pull V) := by
  unfold gap
  rw [inf_comm V, ← Mor.push_inf_pull, Sb.rk_eq, Sb.rk_eq,
    Length.sb_push_monic _ e.hom_monic]
  rfl

/-- Defect bound compensated by a dummy letter g, in all extensions. -/
def Tracks (p : Bench K → Prop) (w δ : ℝ) (g : Mor X X) : Prop :=
  ∀ Q, p Q → ∀ (b : BExt P Q) V, score v a (b.act x) V ≤
    w * rk V + len K Y * (rk V - rk (V ⊓ (b.map g).pull V)) + δ

variable {v a x} {w δ : ℝ} {g : Mor X X}

theorem Tracks.act (h : Tracks v a x p w δ g) (b : BExt P Q) :
    Tracks v a (b.act x) p w δ (b.map g) :=
  fun R hr c V => h R hr (b.seq c) V

theorem track (club : Club p) (many : Plenty K) (hp : p P)
    (hw : score v a x ⊤ = w * len P.H X) (hn : 0 ≤ w) (hd : 0 < δ) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q), ∃ g, Tracks v a (b.act x) p w δ g := by
  rcases ((len K).nonneg Y).eq_or_lt with hy | hy
  · refine ⟨P,hp,.id P,aid _,fun Q _ b V => (score_le ..).trans ?_⟩
    rw [← hy, zero_mul, zero_mul, add_zero]
    exact add_nonneg (mul_nonneg hn ((len Q.H).nonneg V.obj)) hd.le
  have e : (bid v a hy).d x ⊤ = w / len K Y * len P.H X := by
    rw [div_mul_eq_mul_div, ← hw]
    rfl
  obtain ⟨Q,hq,b,g,H⟩ := (bid v a hy).pack x club many hp e
    (div_nonneg hn hy.le) _ (div_pos hd hy)
  refine ⟨Q,hq,b,g.hom,fun R hr c V => ?_⟩
  have k := H R hr c V
  change score _ _ _ _ / len K Y ≤ _ + gap V ((c.iso g).hom.push V) + _ at k
  rw [div_le_iff₀ hy, gap_move, add_mul, add_mul, div_mul_cancel₀ _ hy.ne',
    div_mul_eq_mul_div, div_mul_cancel₀ _ hy.ne', mul_comm (_ - _)] at k
  exact k

end OAI.NumberTheory.Langlands.Law.Print
