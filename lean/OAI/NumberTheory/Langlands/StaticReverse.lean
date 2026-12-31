module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReverseRegs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts

/-!
Reversing port and weave actions; the latter uses tensorator coherence
to transport the spectator. Hence a valid mount reverses to a valid mount-op.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith GaloisReciprocity
open scoped Ac

variable {R S : Arith}

namespace ArithmeticIntersections.Arith.Reversal

variable (d : Reversal R S) {X Y Z : R.G}

theorem reverse_push (e : IsoA X Y) (x : Sb X) :
    d.cut (e.hom.push x) = (d.g.iso e).inv.push (d.cut x) :=
  (d.cut_push ..).trans ((d.g.iso e).pull_eq_push _)

theorem reverse_tensor_top (x : Sb X) :
    d.cut (x.tensor (⊤ : Sb Y)) = (d.mul X Y).hom.push ((d.cut x).tensor ⊤) := by
  rw [Sb.tensor_top, Sb.tensor_top]
  exact d.cut_left x

/-! Tensor-coordinate annihilator on cuts that may involve both factors. -/

def tensorCut (x : Sb (X ⊗ₒ Y)) := (d.mul X Y).inv.push (d.cut x)

theorem tensorCut_eq {x : Sb (X ⊗ₒ Y)} {y} (h : d.cut x = (d.mul X Y).hom.push y) :
    d.tensorCut x = y := by
  rw [tensorCut, h, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

theorem tensorCut_push (x : Sb (X ⊗ₒ Y)) :
    (d.mul X Y).hom.push (d.tensorCut x) = d.cut x := by
  rw [tensorCut, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

theorem tensorCut_whisker (e : IsoA Y Z) (x : Sb (X ⊗ₒ Y)) :
    d.tensorCut ((X ◁ₐ e.hom).push x) =
      (d.g X ◁ₐ (d.g.iso e).inv).push (d.tensorCut x) := by
  apply d.tensorCut_eq
  have h := d.mon.mul_nat (aid X) e.inv
  rw [d.g.map_aid] at h
  refine (d.reverse_push ((tLeft X).iso e) x).trans ?_
  change (d.g.map (X ◁ₐ e.inv)).push (d.cut x) =
    (d.mon.mul X Z).hom.push ((d.g X ◁ₐ d.g.map e.inv).push (d.tensorCut x))
  rw [← d.tensorCut_push x, ← Mor.seq_push, ← Mor.seq_push, h]

theorem tensorCut_assoc (x : Sb (X ⊗ₒ Y)) :
    d.tensorCut ((tAssoc X Y Z).hom.push (x.tensor ⊤)) =
      (d.g X ◁ₐ (d.mul Y Z).hom).push
        ((tAssoc ..).hom.push ((d.tensorCut x).tensor ⊤)) := by
  apply d.tensorCut_eq
  rw [d.reverse_push, d.reverse_tensor_top]
  have h := Sb.push_tensor (d.mul X Y).hom (aid (d.g Z)) (d.tensorCut x) ⊤
  rw [Mor.aid_push, tensorCut_push] at h
  rw [← h]
  have e := d.mon.assoc X Y Z
  apply_fun (fun f => Mor.push f ((d.tensorCut x).tensor ⊤)) at e
  simp only [Mor.seq_push] at e
  exact e

end ArithmeticIntersections.Arith.Reversal

namespace ArithmeticIntersections.Regs

variable (r : Regs finiteKit.groupoid R) (d : Reversal R S) {A B : Alphabet}

theorem reverse_pass (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : (r.tile A).Cut) :
    (r.reverse d).pass p (d.cut x) = d.cut (r.pass p x) := by
  obtain ⟨C, f, rfl⟩ := p.exists_gate
  rw (transparency := .instances) [pass_trans, pass_gate, pass_left,
    pass_trans, pass_gate, pass_left,
    d.reverse_push, d.reverse_push, d.reverse_tensor_top,
    reverse_iso, reverse_mulIso, IsoA.trans_hom, Mor.seq_push]
  rfl

theorem weave_tensorCut (X : R.Bundle) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : (X.tensor (r.tile A)).Cut) :
    (r.reverse d).weave (d.bundle X) p
      (d.tensorCut (X := X.gen) (Y := (r.tile A).gen) x) =
      d.tensorCut (r.weave X p x) := by
  obtain ⟨C, f, rfl⟩ := p.exists_gate
  rw (transparency := .instances) [weave_trans, weave_gate, weave_left,
    weave_trans, weave_gate, weave_left,
    d.tensorCut_whisker, d.tensorCut_whisker, d.tensorCut_assoc,
    reverse_iso, reverse_mulIso, IsoA.trans_hom, wl_seq, Mor.seq_push]
  rfl

theorem reverse_weave (X : R.Bundle) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : (X.tensor (r.tile A)).Cut) :
    (r.reverse d).weave (d.bundle X) p
      ((d.mul X.gen (r.tile A).gen).inv.push (d.cut x)) =
      (d.mul X.gen (r.tile B).gen).inv.push (d.cut (r.weave X p x)) :=
  r.weave_tensorCut ..

end ArithmeticIntersections.Regs

namespace GaloisReciprocity.Mount

variable {T : Static}

@[instance_reducible] def reverse (M : Mount T R) (d : Reversal R S) : MountOp T S :=
  ⟨M.r.reverse d, fun x => d.cut (M.trait x)⟩

theorem Valid.reverse {M : Mount T R} (h : M.Valid) (d : Reversal R S) :
    (M.reverse d).Valid where
  top := (congrArg d.cut h.top).trans d.cut_top
  bot := (congrArg d.cut h.bot).trans d.cut_bot
  sup x y := (congrArg d.cut (h.sup x y)).trans (d.cut_sup ..)
  inf x y := (congrArg d.cut (h.inf x y)).trans (d.cut_inf ..)
  rk_trait x := by
    change rk (d.cut (M.trait x)) = _
    rw [d.rk_cut, M.r.rk_tile_top, h.rk_trait]
  clear {A} x := by
    have hx := h.clear x
    unfold Bundle.Clear at hx
    change (d.bundle (M.r.tile A)).d (d.cut (M.trait x)) = _
    rw [d.d_cut, hx, (M.r.neutral A).deg]
    simp
  push p x := (congrArg d.cut (h.push p x)).trans (M.r.reverse_pass ..).symm

end GaloisReciprocity.Mount
end OAI.NumberTheory.Langlands
