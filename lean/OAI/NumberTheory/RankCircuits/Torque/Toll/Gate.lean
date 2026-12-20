/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Cold
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Transmit
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Cold
public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Pigment

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square HX HX.Obj
set_option synthInstance.maxSize 4096
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor



variable (z : Archive) {m : ℕˢ} (D : Rotor z.Spect m) (s : Slot)

def sorted (r : Orders z.Spect) : (z.main.X s).Flag :=
  (z.main.rampX s).scale (min 1 (max D.a 0)) (by trop) + (z.helm s).stripe (D.paint r)

@[legal] lemma legal_sorted : Legal (@sorted z) := by unfold sorted; legal

def plain : (z.main.X s).Flag :=
  (D.pulse z s).move (D.sorted z s (natural _))

@[legal] lemma legal_plain : Legal (@plain z) := by unfold plain; legal

variable {z}

def gate (T : Torch z) {m : ℕˢ} (D : Rotor z.Spect m) (s : Slot) : (z.main.X s).Flag :=
  (T.yaw s (-D.k)).move (D.plain z s)

@[legal] lemma legal_gate (T : Torch z) :
    Legal (@gate z T) := by unfold gate; legal

section
variable {D} {t : ℝˢ}

namespace Valid

variable (h : D.Valid t)
include h

lemma ink (r) : Printable z.main.G (D.paint r) :=
  h.paint_printable (by trop) r

lemma ma : z.main.G.Mod D.a := by trop [h.a_pos,h.a]

lemma sorted_eq (r) :
    D.sorted z s r =
      (z.main.rampX s).scale D.a h.ma + (z.helm s).stripe (D.paint r) := by
  simp [sorted, max_eq_left h.a_pos.le, min_eq_right h.a]

variable {s}
variable (hs : z.main.Live s)
include hs

lemma stripe_box (r) :
    ((z.helm s).stripe (D.paint r)).box 1 :=
  ((z.hawser.cold_covers hs).stripe (h.ink r)).box (z.hawser.cold_covers hs) (D.paint_abs r)

lemma sorted_box (r) :
    (D.sorted z s r).box (1+D.a/2) := by
  rw [h.sorted_eq]
  exact (((z.main.rampX_box s).scale D.a h.ma).add (h.stripe_box hs r)).mono (by trop [h.a_pos])

lemma plain_box : (D.plain z s).box (1+D.a/2) :=
  (h.sorted_box hs _).move _

lemma gate_box (T : Torch z) : (D.gate T s).box (1+D.a/2) :=
  (h.plain_box hs).move _

end Valid
end

end Prism.Rotor
end OAI.NumberTheory.RankCircuits
