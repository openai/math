module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Swap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Pad
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat

/-! Surface calculus. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable {a : Tube l H M} {d : Bool} {p q : Batch M.N} {v w : Grain M.N}

theorem Pad.across (h : a.Pad d p v) (k : a.Pad d q v) (f : Tape M p q) :
    Carry h.iso k.iso (a.stroke (toll f v)) (a.across d f v) :=
  a.send_square k.fare h.surface (Eventually.of_forall fun _ => by
    rw [cube_p])

theorem Pad.along (h : a.Pad d p v) (k : a.Pad d p w) (g : Shoot M v w) :
    Carry h.iso k.iso (a.stroke (haul p g)) (a.along d p g) :=
  a.send_square k.fare h.surface (Eventually.of_forall fun _ => by
    unfold tap
    rw [cube_v])

variable (a d)

theorem across_id (p v) : a.across d (.id M p) v = 𝟙 _ := by
  cases d <;> simp only [across, static, Tape.wl_id, Tape.wr_id]
  all_goals exact a.send_id _

theorem along_id (p v) : a.along d p (.id M v) = 𝟙 _ := by
  cases d <;>
    simp only [along, tap, dyn, Shoot.tape_id, Tape.wl_id, Tape.wr_id]
  all_goals exact a.send_id _

theorem tap_uses {R : Region M} {g : Shoot M v w}
    (hg : g.tape.Uses a.U R) (t : T) : (a.tap g t).Uses a.U R := (hg.wl _).wr _

theorem interchange {R S : Region M} {f : Tape M p q} {g : Shoot M v w}
    (hf : f.Uses a.U R) (hg : g.tape.Uses a.U S) (h : Apart a.U R S)
    (x : a.Ok (a.surface d q v)) (y : a.Ok (a.surface d p w)) :
    a.across d f v ≫ a.along d q g = a.along d p g ≫ a.across d f w :=
  a.send_square x y (Eventually.of_forall fun t => swap d hf (a.tap_uses hg t) h)

