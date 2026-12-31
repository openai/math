module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube

/-! # Passive lanes with literal moves

Separate seed and passive motions. At a passive X deck (active Y)
the seed motions are swallowed together with the static moves,
while at passive Y they are through-running.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Peak PIT Lab Wall Rees Kiosk Cache.Freight
open _root_.CategoryTheory DG

variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}

structure Gear (d : Deck x) where
  move {a b : d.Line} : (a ⟶ b) → MX M (d.f.obj a).val.box (d.f.obj b).val.box

structure Gear.OK (U : UFrame I) {d : Deck x} (g : Gear d) : Prop where
  uses {a b} (f : a ⟶ b) : (g.move f).Uses U ⊥
  id (a : d.Line) : (g.move (𝟙 a)).Same U (.id _ _)
  seq {a b c} (f : a ⟶ b) (k : b ⟶ c) :
    (g.move (f ≫ k)).Same U ((g.move f).seq (g.move k))
  add {a b} (f k : a ⟶ b) : g.move (f + k) = g.move f + g.move k
  go {a b} (f : a ⟶ b) :
    x.edict.program.Go false (d.f.obj a).val (d.f.obj b).val (g.move f)
  records {a b} (f : a ⟶ b) :
    x.edict.program.arrow (d.f.obj a) (d.f.obj b) (g.move f) = d.f.map f

namespace Lane

variable {j : Peak.Side}

variable (w x y c) in
abbrev Bay (j : Peak.Side) (d : Deck (passive x y j)) := Pad (w.rack x y c j d).x.d

variable {d : Deck (passive x y j)}

def staticSlot (a : Bay w x y c j d) :
    Sheet M.N (passive x y j).P.Yaw :=
  match j with
  | .Y => w.wx x a.s (d.f.obj a.x)
  | .X => w.wy y (d.f.obj a.x)

def bud (a : Bay w x y c j d) : Grain M.N :=
  match j with
  | .Y => w.satellite
  | .X => a.s.grain

def lotGrain (a : Bay w x y c j d) := load (staticSlot a).box (bud a)

/-- Seed/passive-X stack, matching `Kiosk.product`. -/
def stackX (w : Kiosk M) {a b : Grain M.N} {p q : Batch M.N}
    (f : Shoot M a b) (k : MX M p q) :
    MX M ((w.left.batch.mul a.box).mul p) ((w.left.batch.mul b.box).mul q) :=
  ((f.mx.wl w.left.batch).wr p).seq (k.wl (w.left.batch.mul b.box))

def stackY (w : Kiosk M) {p q : Batch M.N} (k : MX M p q) :=
  k.wl (w.right.batch.mul w.satellite.box)

def relay (a b : Bay w x y c j d) (f : Shoot M a.s.grain b.s.grain)
    (k : MX M (d.f.obj a.x).val.box (d.f.obj b.x).val.box) :
    Shoot M (lotGrain a) (lotGrain b) :=
  match j with
  | .Y => toll ((stackX w f k).tape w.mask) _
  | .X => (haul (staticSlot a).box f).seq (toll ((stackY w k).tape w.mask) _)

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
