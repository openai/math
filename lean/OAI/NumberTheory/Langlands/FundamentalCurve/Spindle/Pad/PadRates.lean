module

import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.BoothOffice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RenovateCol
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Passive spectator sheet
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

namespace Pad

def passive (S : Stage M N C) (Y : N) : Sheet S (S.amp Y) where
  w := .one
  E := Y
  ι := Empty
  r := ⟨Empty.elim,Empty.elim,fun i => Empty.elim i⟩
  inc := (tLUnit _).inv

variable {X : C} (s : Sheet S X) (Y : N)
attribute [local instance_reducible] passive Sheet.amp Sheet.tensor

lemma turn : Renovate (s.tensor (passive S Y)) (s.amp Y)
    (.refl _) (.runit _) := by
  refine ⟨.refl _, ?_⟩
  simp only [Sheet.tensor,passive,Sheet.amp,pairMove,Ctx.Iso.coh_runit,
    Stage.join,tInterchange]
  strings [S.amp]

variable [Measured C] [Abel N] [Measured N] [TensorMeasured C] [Booth S]

lemma board : Board (passive S Y) where
  monic := (tLUnit _).inv_monic
  top := by
    rw [Sheet.reg,Mor.push_top]
    erw [(tLUnit _).inv_epic.range]
    exact Booth.laws.regular_top ..

omit [Tensor C] [Measured C] [TensorMeasured C] in
private lemma reflSub (a : Sb X) : (IsoA.refl X).sub a = a := by
  change (aid X).push a = _; simp

lemma reg (v) : (s.amp Y).reg v ↔ (s.tensor (passive S Y)).reg v := by
  simpa only [reflSub] using (turn s Y).recut.reg v

lemma fee {v} (hv : (s.tensor (passive S Y)).reg v) :
    (s.amp Y).g v =
      ((s.tensor (passive S Y)).g v).submatrix Sum.inl Sum.inl := by
  simpa only [reflSub] using! (turn s Y).recut.g hv

lemma len_amp (S : Stage M N C) [Booth S] : len C (S.amp Y) = len N Y :=
  ((Booth.laws (S := S)).amp.len_mul Y).trans (one_mul _)

variable {s}

lemma eval {v} (hv : (s.tensor (passive S Y)).reg v) (Z : M.Sq s.slot) :
    M.eval ((s.amp Y).g v) Z =
    M.eval ((s.tensor (passive S Y)).g v) (Matrix.fromBlocks Z 0 0 0) := by
  rw [fee s Y hv]
  let G : M.Sq (s.slot ⊕ Empty) := (s.tensor (passive S Y)).g v
  have e := M.eval_fromBlocks_zero G Z 0
  rw [map_zero, add_zero] at e; exact e.symm

variable {a b : Sb X}

lemma tensor_reg (ha : s.reg a) : (s.amp Y).reg (a.tensor ⊤) :=
  (reg ..).mpr (bTensor ha (board Y).top)

lemma tensor_fee (hs : Board s) (ha : s.reg a) :
    (s.amp Y).g (a.tensor ⊤) = len N Y • s.g a := by
  have ht := (board (S := S) Y).top
  rw [fee s Y (bTensor ha ht), hs.block (board Y) ha ht, Sb.rk_top,len_amp]
  rfl

lemma rate (hs : Board s) (ha : s.reg a) (hb : s.reg b)
    (h : a ≤ b) (ne : Nonempty s.w.pos)
    {Z : M.Sq s.slot} (hz : M.PSD Z) :
    (shelf (s.amp Y) (Sb.tensor_mono h (le_refl ⊤)) Z).Multiple
      (shelf s h Z) (len N Y) where
  size := by
    change rk (b.tensor _) - rk (a.tensor _) = (rk b - rk a) * _
    rw [sizeTensor, sizeTensor, Sb.rk_top, len_amp, sub_mul]
  total := by
    simp only [shelf, RankIcc.val_top, tensor_fee Y hs hb, tensor_fee Y hs ha, M.smul_eval,
      LinearMap.smul_apply, smul_eq_mul]; ring
  call' t := by
    rw [← len_amp Y S, ← shelf_spectator h hs (board Y) ha hb ne hz]
    let k := Sb.tensor_mono h (le_refl (⊤ : Sb (S.amp Y)))
    have link : (shelf (s.tensor (passive S Y)) k (Matrix.fromBlocks Z 0 0 0)).Link
        (shelf (s.amp Y) k Z) id := by
      refine ⟨Function.surjective_id, Iff.rfl, fun _ => rfl, fun _ => reg .., ?_⟩
      intro x hx
      exact congrArg₂ (· - ·) (eval Y hx Z) (eval Y (bTensor ha (board Y).top) Z)
    exact link.simpleCall t

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
