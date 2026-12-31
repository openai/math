module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.RotorKeys
public import OAI.NumberTheory.Langlands.EN.Shift
import Mathlib.Tactic.Abel

/-!
Ports connecting graph readings to rotor markers.

* High `relay`: left hot, right phase plus noise. Conjugates shear to
  label shift. Thus read agrees, and changed left leg apart from cell.
* Low `jack`: connects to graph reading by partition (not padding).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity Lab

def feedGate (Y Z : ALab finiteKit) (f : Y →+ Z) : Gate (Y.prod Z).lab (Y.prod Z).lab :=
  EN.shear (A := Y.lab) Z ⟨f, trivial⟩

def feedPort (Y Z : ALab finiteKit) (f : Y →+ Z) : Port Z.lab (Y.prod Z).lab :=
  (Port.right Y.lab _).trans (feedGate Y Z f).symm.port

variable {G I : Type} [Finite I] (r : Recipe G I) (i : I)

def relay : Port (r.Hot.prod (r.Phase i)) r.stock.full :=
  (Port.left _ _).prod ((r.sense i).trans (Port.coord _ _))

theorem relay_left : (Port.left _ _).trans (relay r i) = r.hot :=
  Port.left_prod ..

private def slope (g : G) : r.stock.core → r.Phase i := fun x => far r i g x.1

private def slide (g : G) : Gate r.stock.full r.stock.full :=
  r.shift i _ (slope r i g)

private theorem get_relay (u : r.stock.full) :
    (relay r i).get u = (u.1.1, (u.2 i).1 + r.embedNoise i (u.2 i).2) := rfl

private theorem put_relay (u : r.stock.full) (v : r.Hot.prod (r.Phase i)) :
    (relay r i).put u v =
      ((v.1, u.1.2), (Port.coord _ i).put u.2 (v.2 - r.embedNoise i (u.2 i).2, (u.2 i).2)) := rfl

private theorem slide_relay (g : G) (u : r.stock.full) :
    slide r i g u = (relay r i).put u
      (feedGate _ _ (far r i g) ((relay r i).get u)) := by
  let δ : r.Phase i := slope r i g u.1
  let e := r.embedNoise i (u.2 i).2
  rw [put_relay, get_relay]
  have h : (u.2 i).1 + e + δ - e = (u.2 i).1 + δ := by abel
  change slide r i g u =
    (u.1, (Port.coord _ i).put u.2 ((u.2 i).1 + e + δ - e, (u.2 i).2))
  rw [h]
  rfl

private theorem extend {A B : Alphabet} (p : Port A B) (g : Gate A A) (f : Gate B B)
    (hf : ∀ u, f u = p.put u (g (p.get u))) :
    g.symm.port.trans p = p.trans f.symm.port := by
  apply Port.ext
  intro u v
  change p.put u (g.symm v) = f.symm (p.put (f u) v)
  have h : f (p.put u (g.symm v)) = p.put (f u) v := by
    simp [hf]
  rw [← h, f.symm_apply_apply]

private theorem relay_slide (g : G) :
    (feedGate _ _ (far r i g)).symm.port.trans (relay r i) =
      (relay r i).trans (slide r i g).symm.port :=
  extend _ _ _ (slide_relay r i g)

theorem relay_read (g : G) :
    (feedPort _ _ (far r i g)).trans (relay r i) = r.read i g := by
  have h : (Port.right _ _).trans (relay r i) = (r.sense i).trans (r.hole i) :=
    Port.right_prod ..
  rw (transparency := .instances)
    [feedPort, Port.trans_assoc, relay_slide, ← Port.trans_assoc, h]
  rfl

def companion (g : G) : Port r.Hot r.stock.full :=
  (Port.left _ (r.Phase i)).trans
    ((feedGate _ _ (far r i g)).symm.port.trans (relay r i))

theorem listen_apart (g : G) : (r.listen i g).Apart (companion r i g) := by
  rw [companion, relay_slide, ← Port.trans_assoc, relay_left]
  exact (((Port.apart r.stock.core r.stock.Fresh).symm.pre_right (.left r.Hot _)).pre_left
    (.coord r.Cell i)).post (slide r i g).symm.port

def jack : Port (r.Hot.prod r.Hot) r.stock.core :=
  (Port.refl _).prod (.left _ _)

theorem jack_rod (g : G) :
    ((feedPort _ _ (root r g)).trans (jack r)).get = (r.rod g).get := rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
