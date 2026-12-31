module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellCylinder
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Cylinders on drums

Aggregate all cell calculations, possibly with arbitrarily many
(but finite) cells.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {X Y Z W : C} [Measured C]

omit [Tensor C] in
lemma stableOfEq (d : Split Y ι) (K : Sb Y) (h : rk K = ∑ i, rk (beltAt d i K)) :
    d.Stable K := by
  let L := d.mix (fun _ => K)
  have le : L ≤ K := d.mix_const_le K
  have st : d.Stable L := d.stable_mix _
  have eq : L = K := by
    apply eq_of_le_of_rk_ge le
    rw [h,rk_beltAt st]
    simp [L,Belt.ranks,beltAt]
  exact eq ▸ st

lemma sum_lex {A : Type*} [AddCommMonoid A] (f : ι ×ₗ κ → A) :
    ∑ x, f x = ∑ i, ∑ j, f (toLex (i,j)) := by
  rw [← toLex.sum_comp f,Fintype.sum_prod_type]

variable [TensorMeasured C] [LinearOrder ι] [LinearOrder κ]

namespace Drum

variable (d : Drum S ι X Y) (e : Drum S κ Z W)

@[instance_reducible]
def tensor : Drum S (ι ×ₗ κ) (X ⊗ₒ Z) (Y ⊗ₒ W) where
  s := d.s.tensor e.s
  g := d.g.tensor e.g
  μ p := Matrix.fromBlocks (d.μ (ofLex p).1) 0 0 (e.μ (ofLex p).2)

lemma block_tensor (i j) :
    (d.tensor e).block (toLex (i,j)) = (d.block i).tensor (e.block j) :=
  d.g.tensor_block e.g i j

lemma at_tensor (i j) (K : Sb Y) (H : Sb W) :
    ((d.tensor e).atCut (toLex (i,j)) (K.tensor H)).val =
      (d.atCut i K).val.tensor (e.atCut j H).val := by
  change K.tensor H ⊓ (d.tensor e).block _ = _
  rw [block_tensor, meetTensor]; rfl

lemma stable_tensor {K H} (hk : d.g.split.Stable K) (hh : e.g.split.Stable H) :
    (d.tensor e).g.split.Stable (K.tensor H) := by
  apply stableOfEq
  rw [sizeTensor,rk_beltAt hk,rk_beltAt hh,sum_lex,Finset.sum_mul]
  simp only [Finset.mul_sum,Belt.ranks, ← sizeTensor]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg rk (d.at_tensor e i j K H).symm

lemma at_cyl (i j) (K : Sb Y) :
    ((d.tensor e).atCut (toLex (i,j)) (K.tensor ⊤)).val =
      (d.atCut i K).val.tensor (e.block j) := by
  rw [at_tensor]
  rw [show e.atCut j ⊤ = ⊤ from beltAt_top ..]
  rfl

omit [TensorMeasured C] in
lemma masses : ∑ i, rk (d.block i) = len C Y :=
  (d.g.split.len_eq (len C)).symm

omit [Measured C] [TensorMeasured C] in
lemma rng (i) : (d.g.cut i).range = d.block i := d.g.range _

lemma μ_tensor (i j) :
    (d.tensor e).μ (toLex (i,j)) = Matrix.fromBlocks (d.μ i) 0 0 (e.μ j) := rfl

attribute [local instance_reducible] Sheet.tensor

variable [Abel N] [Measured N] [Booth S]

lemma Good.tensor {d e} (hd : (d : Drum S ι X Y).Good) (he : (e : Drum S κ Z W).Good) :
    (d.tensor e).Good where
  board := hd.board.tensor he.board
  cell := by
    rintro ⟨i,j⟩
    exact (hd.cell i).lex he.board (he.cell j)
  herm := by
    rintro ⟨i,j⟩
    exact (hd.herm i).fromBlocks (by simp) (he.herm j)
  net := by
    rintro ⟨i,j⟩
    change sumCell _ _ = rk ((d.tensor e).block (toLex (i,j))) • (d.tensor e).μ (toLex (i,j))
    refine ((hd.cell i).sumLex hd.board he.board (he.cell j)).trans ?_
    rw [rng,rng,hd.net,he.net,block_tensor,sizeTensor,μ_tensor,
      Matrix.fromBlocks_smul,smul_zero,smul_zero,smul_smul,smul_smul,
      mul_comm (rk (e.block j))]

namespace Good
variable {d e} (hd : d.Good) (he : e.Good)
include hd he

omit hd he in
private lemma diagBill {i j : Type} (a b : M.Sq i) (c : M.Sq j) (r t : ℝ) :
    Matrix.fromBlocks (t • a) 0 0 (r • t • c) -
      (r*t) • Matrix.fromBlocks b 0 0 c =
      Matrix.fromBlocks (t • (a - r • b)) 0 0 0 := by
  rw [Matrix.fromBlocks_smul,smul_smul,smul_sub,smul_smul,mul_comm t]
  ext (_|_) (_|_) : 2 <;> simp

lemma local_cyl {K} (hk : d.reg K) (i j) :
    let p := toLex (i,j)
    let k := (d.tensor e).atCut p (K.tensor ⊤)
    (d.tensor e).hit p k ∧
      (d.tensor e).bill p k =
        Matrix.fromBlocks (rk (e.block j) • d.bill i (d.atCut i K)) 0 0 0 := by
  have le := (d.atCut i K).upper.trans (d.rng i).ge
  obtain ⟨r,h⟩ := (hd.cell i).cyl hd.board he.board (he.cell j) le (hk.2 i)
  rw [he.net,e.rng] at h
  rw [e.rng] at r
  dsimp only
  constructor
  · rw [hit,at_cyl]
    exact r
  rw [bill,Belt.ranks,at_cyl,sizeTensor,μ_tensor,bill,Belt.ranks]
  exact (congrArg (· - _) h).trans (diagBill ..)

lemma reg_cyl {K} (hk : d.reg K) :
    (d.tensor e).reg (K.tensor ⊤) :=
  ⟨d.stable_tensor e hk.1 e.g.split.stable_top,
    fun ⟨i,j⟩ => (hd.local_cyl he hk i j).1⟩

omit hd he in
private lemma sumBlocks {I i j : Type} [Fintype I] (a : I → M.Sq i) :
    (∑ k, Matrix.fromBlocks (a k) 0 0 (0 : M.Sq j)) =
      Matrix.fromBlocks (∑ k, a k) 0 0 0 := by
  ext (_|_) (_|_) : 2 <;> simp [Matrix.sum_apply]

lemma cash_cyl {K} (hk : d.reg K) :
    (d.tensor e).cash (K.tensor ⊤) =
      Matrix.fromBlocks (len C W • d.cash K) 0 0 0 := by
  rw [cash,sum_lex]
  rw [cash,← e.masses, Finset.smul_sum, ← sumBlocks]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_smul, ← sumBlocks]
  exact Finset.sum_congr rfl (fun j _ => (hd.local_cyl he hk i j).2)


private lemma call_step (hw : Nonempty d.s.slot)
    {P : M.Sq d.s.slot} (hp : M.PSD P) (J : CutTilt (Sb Y)) (hJ : J.Uses d.reg)
    (i j z) :
    ((d.tensor e).localPrice (Matrix.fromBlocks P 0 0 0) (toLex (i,j))).call
        ((J.refMap (fun K => K.tensor ⊤)).refMap ((d.tensor e).atCut (toLex (i,j)))) z =
      (d.localPrice P i).call (J.refMap (d.atCut i)) z * rk (e.block j) := by
  rw [localPrice,localPrice, Office.call_shift, Office.call_shift,
    μ_tensor, M.eval_fromBlocks_zero]
  simp only [Matrix.toBlocks_fromBlocks₁₁, map_zero, add_zero]
  have sq : (d.tensor e).atCut (toLex (i,j)) ∘ (fun K => K.tensor ⊤) =
      (Belt.cyl (d.block_tensor e i j).symm) ∘ d.atCut i := by
    funext K
    exact RankIcc.ext (d.at_cyl e i j K)
  rw [← CutTilt.refMap_comp, sq, CutTilt.refMap_comp]
  exact (hd.cell i).call_cyl hd.board he.board (he.cell j) hw (d.rng i)
    (e.rng j) _ hp _ ((CutTilt.uses_refMap ..).mpr (hJ.mono fun _ k => k.2 i)) _

lemma call_cyl (hw : Nonempty d.s.slot)
    {P : M.Sq d.s.slot} (hp : M.PSD P)
    (hp' : M.PSD (Matrix.fromBlocks P 0 0 (0 : M.Sq e.s.slot)))
    (J : CutTilt (Sb Y)) (hJ : J.Uses d.reg)
    (z) :
    ((d.tensor e).price (Matrix.fromBlocks P 0 0 0)).call
        (J.refMap (fun K => K.tensor ⊤)) z =
      (d.price P).call J z * len C W := by
  rw [(hd.tensor he).call hp' _ ((CutTilt.uses_refMap ..).mpr
    (hJ.mono fun _ k => hd.reg_cyl he k)), sum_lex, hd.call hp J hJ]
  simp_rw [hd.call_step he hw hp J hJ, ← Finset.mul_sum, e.masses,
    ← Finset.sum_mul]

end Good
end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
