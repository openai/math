module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinTape
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.BatchStorage

/-!
# Spinning preserves hardiness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide

private theorem damage {A : Ac.{0}} [Tensor A] {T : Store.{0}}
    (W : Stock A T) (k : T.Move) {X Y : A} (d : W.arr X Y) :
    let g := W.stored.move k d
    len _ g.ker.obj + len _ g.range.quot = len _ d.ker.obj + len _ d.range.quot := by
  intro g
  let l := len W.C
  have r : l.rk g = l.rk d := by
    have z := W.ctrl.sb_run k (d.push ⊤)
    rw [RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_top, Mor.push_top,Mor.push_top] at z
    exact z
  congr 1
  · have z := (l.ker_add_rk g).trans (l.ker_add_rk d).symm
    rw [r] at z
    exact add_right_cancel z
  · have z := (l.sb_add_quot g.range).trans (l.sb_add_quot d.range).symm
    change l.rk g + _ = _ at z
    rw [r] at z
    exact add_left_cancel z

private theorem same_damage (f : Starlight) (k : f.T.Move) {X Y} (d : f.B.Arr X Y) :
    (f.tight.armor.lamp ()).damage (f.B.s.move k d) =
    (f.tight.armor.lamp ()).damage d := by
  have g : f.B.s.move k d = f.W.stored.move k (X := f.tight.bind.t X) (Y := f.tight.bind.t Y) d :=
    f.W.pull_move _ d k
  simp only [g,Lamp.damage,f.tight.armor.lamp_ν]
  exact damage f.W k (X := f.tight.bind.t X) (Y := f.tight.bind.t Y) d

variable {s : Station I} {a b} {g : Tape (f.press m) a b}

lemma spun_neutral (k : I → f.T.Move) (h : g.Neutral s (f.lamp m)) :
    (g.spun k).Neutral s (f.lamp m) := by
  rw [Tape.neutral_damage] at h ⊢
  apply h.congr
  intro i
  rw [Tape.spun_fire]
  exact (same_damage f (k i) ((f.press m).fire i (g.val i))).symm

lemma spun_hardy (k : I → f.T.Move) (h : Hardy s (f.lamp m) g) :
    Hardy s (f.lamp m) (g.spun k) := by
  obtain ⟨A,ha,p⟩ := h
  refine ⟨A,ha,fun u v E e => ?_⟩
  rw [← Tape.spun_wr]
  exact spun_neutral k (p u v E e)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
