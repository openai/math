module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Lattice properties of a drum
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}

namespace Drum

variable (d : Drum S ι X Y)

/-- Cell preimage. -/
def pre (i) (K : Sb Y) := (d.g.cut i).pull (d.atCut i K).val

lemma reg_iff (K) : d.reg K ↔ d.g.split.Stable K ∧ ∀ i, d.s.reg (d.pre i K) := Iff.rfl

lemma pre_inf (i) (K H) : d.pre i (K ⊓ H) = d.pre i K ⊓ d.pre i H := by
  rw [pre,atCut,beltAt_inf]
  exact (d.g.cut i).flip.push_inf (by rw [RelA.ker_flip,d.g.mulVal]; exact bot_le)

lemma at_sup {K H} (k : d.g.split.Stable K) (l : d.g.split.Stable H) (i) :
    d.atCut i (K ⊔ H) = d.atCut i K ⊔ d.atCut i H :=
  RankIcc.ext (k.part_sup l _)

lemma pre_sup {K H} (k : d.g.split.Stable K) (l : d.g.split.Stable H) (i) :
    d.pre i (K ⊔ H) = d.pre i K ⊔ d.pre i H := by
  rw [pre,d.at_sup k l]
  exact (d.g.cut i).flip.push_sup (by rw [RelA.dom_flip,d.g.range]; exact (d.atCut i K).upper)

lemma pre_bot (i) : d.pre i ⊥ = (d.g.cut i).ker := by
  simp [pre,atCut]

lemma pre_top (i) : d.pre i ⊤ = (d.g.cut i).dom := by
  rw [pre,atCut,beltAt_top,RankIcc.val_top,← d.g.range]
  simpa [sup_eq_left.mpr (d.g.cut i).ker_le_dom] using (d.g.cut i).pull_push ⊤

lemma cash_eq [Measured C] (K) :
    d.cash K =
      ∑ i, (d.s.g (d.pre i K) - d.s.g (d.g.cut i).ker -
        rk (d.atCut i K) • d.μ i) := rfl

lemma cash_bot [Measured C] : d.cash ⊥ = 0 := by
  simp [cash_eq,pre_bot,atCut,Belt.ranks,Sb.rk_bot]

namespace Good

variable {d} [Measured C] (h : d.Good)
include h

lemma top : d.reg ⊤ := by
  rw [reg_iff]
  simp only [pre_top]
  exact ⟨d.g.split.stable_top,fun i => (h.cell i).hi⟩

lemma cash_top : d.cash ⊤ = 0 := by
  rw [cash_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pre_top,atCut,beltAt_top,Belt.ranks,RankIcc.val_top]
  exact sub_eq_zero.mpr (h.net i)

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable {K H : Sb Y}

lemma inf (k : d.reg K) (l : d.reg H) : d.reg (K ⊓ H) := by
  rw [reg_iff]; simp only [pre_inf]
  exact ⟨k.1.inf l.1, fun i => h.board.inf (k.2 i) (l.2 i)⟩

omit h in
lemma _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.reg_sup (k : d.reg K) (l : d.reg H) : d.reg (K ⊔ H) := by
  rw [reg_iff]; simp only [pre_sup d k.1 l.1]
  exact ⟨k.1.sup l.1, fun i => bSup (k.2 i) (l.2 i)⟩

lemma cash_herm (k : d.reg K) : (d.cash K).IsHermitian := by
  rw [cash_eq,Matrix.IsHermitian,Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ki : d.s.reg (d.pre i K) := k.2 i
  exact ((bHerm ki).sub (bHerm (h.cell i).lo)).sub ((h.herm i).smul (by simp [IsSelfAdjoint]))

lemma super_add (k : d.reg K) (l : d.reg H) {P : M.Sq d.s.slot} (hp : M.PSD P) :
    M.eval (d.cash K) P + M.eval (d.cash H) P ≤
      M.eval (d.cash (K ⊔ H)) P + M.eval (d.cash (K ⊓ H)) P := by
  simp only [cash_eq,M.sum_eval,LinearMap.sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [M.sub_eval,M.smul_eval,LinearMap.sub_apply,LinearMap.smul_apply]
  have ki : d.s.reg (d.pre i K) := k.2 i
  have li : d.s.reg (d.pre i H) := l.2 i
  rw [pre_inf,pre_sup d k.1 l.1,d.at_sup k.1 l.1,
    show d.atCut i (K ⊓ H) = _ from beltAt_inf d.g.split i K H,
    sub_add_sub_comm, sub_add_sub_comm (M.eval _ _ - _) _ _ _]
  rw [← add_smul,← add_smul,Ranked.rk_sup_add_rk_inf]
  linarith only [h.board.supMod ki li hp]

end Good
end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
