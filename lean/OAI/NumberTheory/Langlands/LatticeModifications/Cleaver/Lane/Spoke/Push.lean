module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Spoke.Trundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Obligation
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Road

/-! # Pref motion formulas, including a static column -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


namespace Spoke
-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

open Shuttle

variable {h : Heart} {A : Mint h} {H : Hedge M} {g : Gear d}
variable (s : Spoke w x y c j A H g)

abbrev peg (a : Bay w x y c j d) :=
  s.charge.kick.obj a

variable {a b : Bay w x y c j d}

theorem pref_zero (u : a ⟶ b) (zero : u.s = 0) :
    s.pref.map u = 0 := by
  have v := s.charge.sound.winds s.burnished
  change v.arrow u.s u.x = 0
  rw [zero, v.arrow_zero]

theorem pref_motion (u : a ⟶ b)
    (σ : w.hedge.Arrow a.s.grain b.s.grain) (eq : catchEdge _ _ σ = u.s)
    (e : H.grove.edge (s.peg a) (s.peg b))
    (q : (relay a b σ.shoot (g.move u.x)).Same H.st.U e.shoot) :
    s.pref.map u = s.ρ.map e := by
  have z : Gleam σ.shoot u.s := by rw [← eq]; exact .caught ..
  exact (s.charge.sound.lift_edge s.burnished a b σ u z).trans
    (s.burnished.eq _ _ (.of_same q))
variable {dy : Deck y} {gy : Gear dy}
variable (z : Spoke w x y c .X A H gy)

open Twins

variable (p : dy.Line) (hp : High w dy c p)

theorem pref_static {a b : w.Seed}
    (σ : w.hedge.Arrow a.grain b.grain)
    (e : H.grove.edge (z.peg ((column x p hp).obj a)) (z.peg ((column x p hp).obj b)))
    (q : e.shoot = haul (w.wy y (dy.f.obj p)).box σ.shoot) :
    (column x p hp ⋙ z.pref).map (catchEdge a b σ) = z.ρ.map e := by
  apply z.pref_motion _ σ rfl
  rw [q]
  have h := relay_same ((column x p hp).obj a) ((column x p hp).obj b) σ.shoot (z.charge.ok.id p)
  have last (p : Batch M.N) (c : Grain M.N) {b} (f : Shoot M b (load ((w.right.batch.mul w.satellite.box).mul p) c)) :
      f.seq (toll ((stackY w (.id M p)).tape w.mask) c) = f := by
    have tape (p) : (MX.id M p).tape w.mask = Tape.id M p := rfl
    rw [stackY, MX.wl_id, tape, toll_id', Shoot.seq_id]
  refine (congrArg (Shoot.Same H.st.U (relay ((column x p hp).obj a) ((column x p hp).obj b) σ.shoot (gy.move (𝟙 p))))
    (last (dy.f.obj p).val.box b.grain (haul _ σ.shoot))).mp h

theorem pref_add :
    (column x p hp ⋙ z.pref).Additive :=
  ⟨fun {a b} f g =>
    (z.charge.sound.winds z.burnished).arrow_addS
      ((column x p hp).obj a) ((column x p hp).obj b) f g (𝟙 p)⟩

end Spoke
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
