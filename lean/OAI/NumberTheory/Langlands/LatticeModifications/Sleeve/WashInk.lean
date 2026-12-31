module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Motion

/-!
# Unary plates print through a shade
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]

variable {U : UFrame I} {p q : Lamps M} {w : Wash U p q}
    {a : Batch M.N} {g : (plank U q).ok (glow q a)}

abbrev ink (U : UFrame I) {p : Lamps M} (a : Batch M.N) (P : Plate p) :
    Sb (wire U p a) :=
  (wheel U p).fuse.cut (P.claim (Office.forms M a))

namespace Wash

variable (w g)

lemma shift_push (T : Sb (meal U q a)) :
    (w.shift a).hom.push ((light U (films p)).sub (w.F.sub T)) =
      w.relay.af.sub ((w.path.beam U).sub T) := by
  have h := (w.relay.compare w.path (amberPath (films p))).push_sub T
  rw [w.relay.step_exact _ _ |>.seq_sub, w.path.beam_exact U |>.seq_sub] at h
  exact h

lemma blush {s : Sides q a} :
    (w.path.beam U).sub (morsel U q s) =
      (w.socket g).hom.push ((wheel U q).fuse.cut s) := by
  rw [morsel,(plank U q).totalSub_eq _ g,(w.path.beam_exact U).sub_push]
  erw [w.path.beam_sub U ((plank U q).obj (glow q a) g) s]
  have e (i : I) : (w.path.inc i).sub (s i) = s i := AF.id_sub _
  simp only [e]
  rfl

lemma reduces (r : Sides p a) (s : Sides q a)
    (red : ∀ᶠ i in U.f, (w.S i).Reduces (r i) (s i)) :
    (w.drain a).push ((wheel U p).fuse.cut r) =
      w.relay.af.sub ((wheel U q).fuse.cut s) := by
  rw [w.down.annual.cut]
  unfold drain Curtain.Down.drain
  erw [← Fuse.cut_push]
  apply Fog.cut_congr
  filter_upwards [red,w.down.clean_eventually] with i h k
  change (w.S.clean i).Reduces (r i) (s i)
  rwa [k]

lemma prints_of_reduces (r : Sides p a) (s : Sides q a)
    (red : ∀ᶠ i in U.f, (w.S i).Reduces (r i) (s i)) :
    w.Prints g ((wheel U p).fuse.cut r) (morsel U q s) := by
  apply (w.shift a).hom_monic.push_injective
  rw [← Mor.seq_push,w.copy_shift,w.shift_push,w.blush g,w.relay.exact.sub_push,
    Mor.seq_push,w.reduces r s red]

lemma prints_salad [ShadeTools] {s : Station I} {w : Wash s.U p q}
    (g : (plank s.U q).ok (glow q a))
    {P : Plate p} {Q : Plate q} (m : Shades.Matches w.S s P Q) (x : Qty) :
    w.Prints g (ink s.U a P) (Q.salad s.U x a) :=
  w.prints_of_reduces g _ _ (m.claim w.down _)
