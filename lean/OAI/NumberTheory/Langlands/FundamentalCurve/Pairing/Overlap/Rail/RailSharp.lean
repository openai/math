module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailGrid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailReturn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailPackets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.OverlapFee

/-! # Hereditary sharpness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}
variable [W.Laws]

variable {a : Dyad X} {b : Dyad Y}

def sub_coupling (c : Corner X Y) (hi : W.score.rat c.i) (hp : W.score.rat c.p)
    (h : b.Arrow a c.i) :
    (r.grid a).Coupling (r.grid b) where
  fee := r.cost c.i
  inf := r.cost_inf hi
  sup := r.cost_sup hi
  b n := r.turns (b.t n) (a.t n) (h.t n) ..
  c n := r.turns (b.s n) (a.s n) (h.s n) ..
  r := r.cost c.p (r.base _) (r.base _)
  back _ _ := r.sub_return c hi hp ..
  far n _ _ := by
    rw [grid_D,grid_D]
    exact r.sub_far c hi hp _ _ (h.u n) ..

def quot_coupling (c : Corner X Y) (hi : W.score.rat c.i) (hp : W.score.rat c.p)
    (h : a.Arrow b c.p) :
    (r.grid a).flip.Coupling (r.grid b).flip where
  fee x y := r.cost c.p y x
  inf _ _ _ _ := r.cost_sup hp ..
  sup _ _ _ _ := r.cost_inf hp ..
  b n := r.turns (a.t n) (b.t n) (h.t n) ..
  c n := r.turns (a.s n) (b.s n) (h.s n) ..
  r := r.cost c.i (r.base _) (r.base _)
  back _ _ := by
    erw [Meter.flip_gain,Meter.flip_gain]
    exact r.quot_return c hi hp ..
  far n x y := by
    erw [Meter.flip_gain,Meter.flip_gain]
    change (r.meter Y).gain x ((r.grid b).D n) ≤
      _ + (r.meter X).gain y ((r.grid a).D n) + _
    rw [grid_D,grid_D]
    exact r.quot_far c hi hp _ _ (h.u n) ..

include r in
theorem hereditary : Hereditary W := by
  intro X Y a b c hi hp h
  rw [← r.grid_sharp, ← r.grid_sharp]
  rcases h with h|h
  · exact (r.sub_coupling c hi hp h).sharp
  · rw [← Meter.Grid.flip_sharp (r.grid a), ← Meter.Grid.flip_sharp (r.grid b)]
    exact (r.quot_coupling c hi hp h).sharp

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
