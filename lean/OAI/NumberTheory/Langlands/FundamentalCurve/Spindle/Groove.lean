module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Recut
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Grooves: presenting the same associated graded
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι κ : Type} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
variable {X Y Z W : C} {d : Drum S ι X Y} {e : Drum S κ Z W}
variable {b : IsoA Y W} {σ : e.s.slot ≃ d.s.slot}

structure Groove (d : Drum S ι X Y) (e : Drum S κ Z W)
    (b : IsoA Y W) (σ : e.s.slot ≃ d.s.slot) (τ : ι ≃ κ) : Prop where
  rebill (i) : Rebill d.s e.s (d.g.cut i) (e.g.cut (τ i)) b σ

variable {τ : ι ≃ κ}

namespace Groove

variable (h : Groove d e b σ τ)
include h

lemma block (i) : e.block (τ i) = b.sub (d.block i) := by
  rw [← d.rng,← e.rng, (h.rebill i).range]

lemma at_sub (i) (K : Sb Y) :
    (e.atCut (τ i) (b.sub K)).val = b.sub (d.atCut i K).val := by
  change _ ⊓ e.block _ = b.sub (_ ⊓ _)
  rw [h.block,map_inf]

lemma hit (i) (K : Sb Y) :
    e.hit (τ i) (e.atCut _ (b.sub K)) ↔ d.hit i (d.atCut i K) := by
  rw [Drum.hit,h.at_sub]
  exact (h.rebill i).reg _

variable [Measured C]

omit h [Tensor C] in
lemma ranks (b : IsoA Y W) (K : Sb Y) : rk (b.sub K) = rk K :=
  (len C).sb_push_monic b.hom_monic K

lemma stable (K : Sb Y) :
    e.g.split.Stable (b.sub K) ↔ d.g.split.Stable K := by
  have q (i) : rk (beltAt e.g.split (τ i) (b.sub K)) = rk (beltAt d.g.split i K) := by
    rw [Belt.ranks,Belt.ranks]
    change rk (e.atCut _ _).val = _
    rw [h.at_sub,ranks]
  constructor
  · intro v
    apply stableOfEq
    have l := rk_beltAt v
    rw [ranks, ← τ.sum_comp] at l
    simpa only [q] using l
  · intro v
    apply stableOfEq
    rw [ranks, ← τ.sum_comp]
    simpa only [q] using (rk_beltAt v)

lemma reg (K : Sb Y) : e.reg (b.sub K) ↔ d.reg K := by
  rw [Drum.reg,Drum.reg,h.stable, τ.forall_congr_right.symm]
  simp only [h.hit]

variable (hd : d.Good) (he : e.Good)
include hd he

lemma mean (i) (hi : rk (d.block i) ≠ 0) :
    e.μ (τ i) = (d.μ i).submatrix σ σ := by
  have q := (h.rebill i).sum (hd.cell i)
  rw [he.net,hd.net,h.block,ranks] at q
  exact smul_right_injective _ hi q

lemma bill (i) {K : Sb Y} (hk : d.reg K) :
    e.bill (τ i) (e.atCut _ (b.sub K)) =
      (d.bill i (d.atCut i K)).submatrix σ σ := by
  rw [Drum.bill,Drum.bill,Belt.ranks,Belt.ranks,h.at_sub,ranks,
    (h.rebill i).g (hk.2 i)]
  by_cases hi : rk (d.block i) = 0
  · have k : rk (d.atCut i K).val = 0 :=
      le_antisymm ((rk_mono (d.atCut i K).upper).trans hi.le)
        ((Sb.rk_bot _).ge.trans (rk_mono bot_le))
    rw [k,zero_smul,zero_smul]; rfl
  rw [h.mean hd he i hi]; rfl

lemma cash {K} (hk : d.reg K) :
    e.cash (b.sub K) = (d.cash K).submatrix σ σ := by
  rw [Drum.cash, Drum.cash, ← τ.sum_comp]
  simp_rw [fun i => h.bill hd he i hk]
  ext i j : 2
  simp [Matrix.sum_apply]

lemma link (P : M.Sq d.s.slot) :
    (d.price P).Link (e.price (P.submatrix σ σ)) b.sub where
  onto := b.sub.surjective
  le := b.sub.le_iff_le
  rk' := ranks b
  reg := h.reg
  fee K hk := by
    change M.eval (e.cash _) _ = _
    rw [h.cash hd he hk, M.eval_reindex]
    rfl

end Groove
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
