module

public import OAI.NumberTheory.Langlands.EN.Scene
public import OAI.NumberTheory.Langlands.ALab.Plan.Wire
public import OAI.NumberTheory.Langlands.Arrows.Scene.Lens
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Reading on wires

For either local windows or generic indicators, `l.readWire w u` interprets
a subobject `u` as an emitter on an arbitrary wired label. It is just `l.read`
transported by the wire's gate.

In particular, approximate gates dually give isomorphisms (`Wire.isoOfGate`).
Pushing subobjects then reads as acting by the **inverse** gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ALab.Plan.Wire

variable {K : LabelKit} {P : Plan K} {A B : ALab K}
variable (w : P.Wire A) (v : P.Wire B)

/-- The presenting gate regarded as approximately additive. -/
def approxGate : ApproxGate P.N (P.label w.row) A :=
  .exact _ w.gate (map_add w.equiv)

/-- Dual row isomorphism. -/
def isoOfGate (e : ApproxGate P.N A B) : IsoA v.row w.row where
  hom := w.dual v e.fwd
  inv := v.dual w e.symm.fwd
  hom_inv := by
    rw [← dual_comp, ← v.dual_id]
    exact congrArg _ (Approx.ext e.gate.apply_symm_apply)
  inv_hom := by
    rw [← dual_comp, ← w.dual_id]
    exact congrArg _ (Approx.ext e.gate.symm_apply_apply)

end ALab.Plan.Wire

namespace Arrows.Scene.Lens

open EN ALab
open scoped Ac

variable {K : LabelKit} {G : Geo K} [EmSceneTheorem] [Control G] [Split G]
variable {P : Plan K} {hr : RatesOK G P.N}
variable {D : Ac.{0}} [Abel D] [Measured D] {F : AF P.rows D} {a b : ℝ}
variable (l : (emScene G P hr).Lens F a b)
variable {A B : ALab K} (w : P.Wire A) (v : P.Wire B)

/-- Read as an emitter on a wired label. -/
def readWire (u : Sb (F w.row)) : Em G A :=
  Em.act hr w.approxGate (l.read u)

theorem state_readWire (u : Sb (F w.row)) :
    (l.readWire w u).state = push w.gate (Em.state (l.read u)) := rfl

theorem readWire_wire (X) (u : Sb (F X)) :
    l.readWire (P.wire X) u = l.read u :=
  Em.ext (push_refl _)

theorem readWire_le_readWire {u u' : Sb (F w.row)} :
    l.readWire w u ≤ l.readWire w u' ↔ u ≤ u' :=
  (Em.action hr w.approxGate).le_iff_le.trans l.read_le_read

theorem readWire_injective : Function.Injective (l.readWire w) :=
  (Em.action hr w.approxGate).injective.comp l.read_injective

theorem readWire_inf (u u' : Sb (F w.row)) :
    l.readWire w (u ⊓ u') = l.readWire w u ⊓ l.readWire w u' := by
  rw [readWire, read_inf]
  exact (Em.action hr w.approxGate).map_inf _ _

theorem readWire_sup (u u' : Sb (F w.row)) :
    l.readWire w (u ⊔ u') = l.readWire w u ⊔ l.readWire w u' := by
  rw [readWire, read_sup]
  exact (Em.action hr w.approxGate).map_sup _ _

theorem readWire_bot : l.readWire w ⊥ = Em.c G A a := by
  rw [readWire, read_bot, emScene.anchor, Em.act_c]

theorem readWire_top : l.readWire w ⊤ = Em.c G A b := by
  rw [readWire, read_top, emScene.anchor, Em.act_c]

theorem c_le_readWire (u : Sb (F w.row)) : Em.c G A a ≤ l.readWire w u :=
  (l.readWire_bot w).symm.le.trans ((l.readWire_le_readWire w).mpr bot_le)

theorem readWire_le_c (u : Sb (F w.row)) : l.readWire w u ≤ Em.c G A b :=
  ((l.readWire_le_readWire w).mpr le_top).trans (l.readWire_top w).le

theorem caps_readWire (u : Sb (F w.row)) : Caps A (l.readWire w u).state a b :=
  ⟨l.le, l.c_le_readWire w u, l.readWire_le_c w u⟩

theorem len_readWire (u : Sb (F w.row)) :
    (len D).sb u = rk (l.readWire w u) - a * rate G A.lab := by
  rw [l.len_sb, readWire, Em.rk_act, ← rate_gate G w.gate]
  rfl

theorem rk_readWire (u : Sb (F w.row)) :
    rk (l.readWire w u) = (len D).sb u + a * rate G A.lab := by
  rw [l.len_readWire w, sub_add_cancel]

include l in
theorem len_wire : len D (F w.row) = (b - a) * rate G A.lab := by
  rw [← (len D).sb_top, l.len_readWire w, readWire_top, Em.rk_c, sub_mul]

theorem test_dual (f : Approx P.N A B) (u : Sb (F v.row)) (t : Sb (F w.row)) :
    (F.map (w.dual v f)).push u ≤ t ↔
      Emit B f.toMap (l.readWire w t).state (l.readWire v u).state := by
  rw [l.test, Plan.Wire.dual_def, emScene.arr_dual, readWire, readWire, Em.emit_act_iff,
    Em.state_act, emit_push_iff]
  rfl

theorem test_exact (f : A.Hom B) (u : Sb (F v.row)) (t : Sb (F w.row)) :
    (F.map (w.exact v f)).push u ≤ t ↔
      Emit B f.toMap (l.readWire w t).state (l.readWire v u).state :=
  l.test_dual w v (.exact _ f) u t

theorem readWire_prod (u : Sb (F w.row)) (t : Sb (F v.row)) :
    l.readWire (w.prod v) ((F.bipIso ..).inv.push (u.prod t)) =
      (l.readWire w u).pair (l.readWire v t) := by
  rw [readWire, read_prod, emScene.pair]
  exact Em.ext (push_prod w.gate v.gate _ _)

theorem readWire_prodSb (u : Sb (F w.row)) (t : Sb (F v.row)) :
    l.readWire (w.prod v) (F.prodSb u t) = (l.readWire w u).pair (l.readWire v t) := by
  rw [← l.readWire_prod]
  apply congrArg
  rw [← IsoA.pull_eq_push]
  rw [Sb.prod, Mor.pull_inf, ← Mor.seq_pull, ← Mor.seq_pull,
    AF.bipIso_hom_fst, AF.bipIso_hom_snd, AF.prodSb]

theorem readWire_push_gate (e : ApproxGate P.N A B) (u : Sb (F v.row)) :
    l.readWire w ((F.map (w.dual v e.fwd)).push u) = (l.readWire v u).act hr e.symm := by
  let t := (F.map (w.dual v e.fwd)).push u
  have h : (F.map (v.dual w e.symm.fwd)).push t = u := by
    let i := F.iso (w.isoOfGate v e)
    change i.inv.push (i.hom.push u) = u
    rw [← Mor.seq_push, i.hom_inv, Mor.aid_push]
  apply le_antisymm
  · rw [Em.le_def, Emits, Em.state_act, emit_push_iff]
    exact (l.test_dual v w e.symm.fwd t u).mp h.le
  · rw [Em.le_def, Emits, Em.emit_act_iff]
    exact (l.test_dual w v e.fwd u t).mp le_rfl

theorem readWire_pull_gate (e : ApproxGate P.N A B) (u : Sb (F w.row)) :
    l.readWire v ((F.map (w.dual v e.fwd)).pull u) = (l.readWire w u).act hr e := by
  change l.readWire v ((F.iso (w.isoOfGate v e)).hom.pull u) = _
  rw [IsoA.pull_eq_push]
  exact l.readWire_push_gate v w e.symm u

theorem readWire_iso (v : P.Wire A) (u : Sb (F w.row)) :
    l.readWire v ((F.map (w.iso v).hom).push u) = l.readWire w u :=
  (l.readWire_push_gate v w (.refl ..) u).trans (Em.ext (push_refl _))

end Arrows.Scene.Lens
end OAI.NumberTheory.Langlands
