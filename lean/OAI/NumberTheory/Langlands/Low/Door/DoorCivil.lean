module

public import OAI.NumberTheory.Langlands.DoorPay
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil
import OAI.NumberTheory.Langlands.Low.Door.Ready
import OAI.NumberTheory.Langlands.Cloud.CloudShade
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorFloats

/-!
# The door's window is civil
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open scoped Ac

open LatticeModifications Lander
set_option autoImplicit false

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {F : TFun A.center.N (FB C)}
  (L : Door A.center F)
  (d e : {x : ℝ // 0 < x})

theorem pay_civil (h : d ≤ e) :
    (L.pay d e).Civil d e (A.armor.lamp d) where
  valid := L.pay_valid d e
  width := rfl
  good := A.lamp_good h
  fit := ⟨(A.armor.socket e).fit⟩
  backlit := A.armor.backlit e
  unit := A.lamp_unit h
  factor := rfl
  tau := rfl
  inner := ⟨A.lamp_compat d e _, A.ker_scalar h⟩
  zero := A.scalar_nonpos e
  add := A.scalar_add e
  kill := A.scalar_kill e
  shade := ⟨_, A.shade_sound h⟩

theorem locker_floats {E} (h : A.armor.B.rank E = 1) :
    (L.locker e).c.Floats E :=
  A.armor.floats _ (L.locker_rank e) h

theorem window_civil (s : Spigot.Supply A.center.W.rank) : L.window.Civil where
  civil {d e} hd le := by
    change (L.pay (Cloud.normalize d) (Cloud.normalize e)).Civil d e
      (A.armor.lamp (Cloud.normalize d))
    rw [Cloud.normalize_pos hd, Cloud.normalize_pos (hd.trans_le le)]
    exact L.pay_civil _ _ le
  width hd := congrArg Subtype.val (Cloud.normalize_pos hd)
  rank _ := L.locker_rank _
  stock e := {
    ready := L.ready (maximal_center A) s (Cloud.normalize e).property
      (L.locker_floats (Cloud.normalize e))
    ranks := L.ranks
  }
  sal _ := On.rectangle
  tick t := ⟨_, fun _ _ => A.eval_tick _ t _⟩

theorem window_clear
    (all : ∀ {d} (hd : 0 < d) {X} (u : Sb (win d (F X))), L.On hd u) :
    L.window.Clear :=
  fun e => all (Cloud.normalize e).property

end OAI.NumberTheory.Langlands.Low.Door
