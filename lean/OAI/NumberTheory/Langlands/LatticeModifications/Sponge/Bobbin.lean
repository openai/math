module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PullThrough
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spindle
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Shuttle
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.DoubleSpray
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Assembling Loom
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo
open scoped Ac

variable {I : Type} {t : Twin} {S T : Finset ℕ} {x y : Qty}

section

variable {s : Station I} {M : Machine I} {p : Lamps M} {X Y : Batch M.N}

lemma Orientation.tandem (o : Orientation t S T) (a : Tandem s p S T x X) :
    Tandem s p {t.x} {t.y} x X := by
  rcases o with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact a
  · exact ⟨a.toShoal, a.white, a.right, a.left, a.holds⟩

variable [Serre.Available.{0}]

lemma coil_current (o : Orientation t S T) {i} (g : CoilRoute s p S T x X Y i) :
    Current s p True (Tandem s p {t.x} {t.y} x) X Y i := by
  induction g with
  | edge l r e =>
    obtain ⟨f,h,-,g⟩ := e
    exact .edge (o.tandem l) (o.tandem r) ⟨f,h,fun _ => g⟩
  | symm _ g => exact .symm g
  | trans _ _ g h => exact .trans g h

lemma switch_clutch (o : Orientation t S T)
    {Z : Type} {r : Recipe s.U p Z} {wide : Qty → Prop}
    (sw : Switching s t r wide) (w : wide x) : Clutch s r S T x :=
  fun l r _ g => sw w l r (coil_current o g)

end

variable {K : Ac.{0}} [Tensor K] {L : Theme I} {e : Years K L}
variable {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {m : L.Records}

private lemma aboard {F : Face} (h : Primed U p d F m) :
    Aboard (m.station U F) (e.lamp m) := h.age.choose_spec.aboard

variable [Haul.Ready]

lemma slot_spin (h : Tide.Ready U p d t m) (o : Orientation t S T) (x : Qty) :
    Spindle ((m.station U t.face).onSlots S) (e.lamp m) x :=
  (onSlots_restart U m rfl).symm.spindle
    (spindle (aboard (o.primed h)) (o.nonempty h) x)

lemma winds [Serre.Available.{0}]
    (h : Tide.Ready U p d t m) (o : Orientation t S T) (x y : Qty) :
    Wound (m.station U t.face) (e.lamp m) S T x y where
  toFabric := o.fabric h
  good i := (lamps_balanced h i).toGood
  neutral := fun f l r => (Tape.neutral_iff_meal (lamps_balanced h) l r f).mp
  coils := {
    wr := fun _ l r k _ hard => (hardy_together h o l r (k.swarm le_rfl) hard).1
    wl := fun _ l r k _ hard => (hardy_together h o.flip l r (k.swarm le_rfl) hard).2
  }
  spin := slot_spin h o x
  spin' := slot_spin h o.flip y

theorem bobbin : Loom where
  drifts h o s w := (winds h o _ _).drifts (switch_clutch o s w)
  jacquard h o wx wy := by
    obtain ⟨_,cal,-⟩ := h.xy.calories
    exact ⟨o.fabric h, ⟨_,cal⟩, wx, wy, shuttle h o (aboard h.xy).toAdjusted
      (aboard (o.primed h)).toAdjusted (aboard (o.flip.primed h)).toAdjusted wx wy⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
