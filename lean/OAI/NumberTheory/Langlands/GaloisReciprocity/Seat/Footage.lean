module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps

/-!
# Coherent footage under peeling

Capsule for the common step of comparing *evaluated* lengths of
expressions in apertures by peeling, using an auxiliary radial shuttle
for width independence. `Base` gives sufficient width coherence, based
at a fixed width.

No marginal or pane theorem needed. The peel calculus is used as a black
box here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} (k : Seat R K)
variable (P : k.Peeler) (C : R.Bundle) (p : Nat.Primes) (a b : ℝ)

abbrev Footage := ∀ w : ℝ, k.Acut C w p a b

/-- A coherent footage is contained in a broad aperture and transported
by any lossless shutter from above to the base width v. -/
structure Base (F : Profile K.G) (v : ℝ) (x : k.Footage C p a b) : Prop where
  broad : F.mass ≤ v
  le {w} (hw : v ≤ w) : x w ≤ k.aper C w p a b F
  carry {q w} (r : k.Shuttle C q v w p F) : k.radWin C q v w p a b (x w) = x v

/-- Laws used for peeling coherently. -/
structure Rehearsal : Prop extends k.Laws where
  hp : p ∈ k.m.retained
  calcG : P.Calculus
  calcL (e : k.P.Eval p) : P.LCalculus e

variable {k P C p a b}
variable {x y : k.Footage C p a b} {F G H : Profile K.G} {v w : ℝ}

namespace Base

theorem aper (hw : F.mass ≤ v) :
    k.Base C p a b F v (fun w => k.aper C w p a b F) :=
  ⟨hw, fun _ => le_rfl, fun r => r.carry a b⟩

theorem sup (hx : k.Base C p a b F v x) (hy : k.Base C p a b F v y) :
    k.Base C p a b F v (x ⊔ y) where
  broad := hx.broad
  le h := sup_le (hx.le h) (hy.le h)
  carry r := ((k.ferry_radWin ..).sup ..).trans (congrArg₂ _ (hx.carry r) (hy.carry r))

theorem inf (hx : k.Base C p a b F v x) (hy : k.Base C p a b F v y) :
    k.Base C p a b F v (x ⊓ y) where
  broad := hx.broad
  le h := inf_le_left.trans (hx.le h)
  carry r := ((r.fast a b).inf (hx.le r.le) (hy.le r.le)).trans
    (congrArg₂ _ (hx.carry r) (hy.carry r))

end Base

namespace Rehearsal
variable (h : k.Rehearsal P p)
include h

theorem station_rehearsal : k.Station p := h.station h.hp

theorem base_mono (hx : k.Base C p a b F v x) (le : F.toFun ≤ᵐ[K.κ] G)
    (hv : G.mass ≤ v) : k.Base C p a b G v x where
  broad := hv
  le hw := (hx.le hw).trans (h.station_rehearsal.sp_mono _ _ _ _
    (h.slot_mono C (G.mass_nonneg.trans (hv.trans hw)) le))
  carry r := hx.carry (r.mono le)

theorem base_aper (le : G.toFun ≤ᵐ[K.κ] F) (hv : F.mass ≤ v) :
    k.Base C p a b F v (fun w => k.aper C w p a b G) :=
  h.base_mono (Base.aper ((mass_le le).trans hv)) le hv

theorem base_read {u : k.Ink C} (hx : k.Read C F u) (hv : F.mass < v) :
    k.Base C p a b F v (fun w => k.sp C w p a b (u w)) where
  broad := hv.le
  le hw := h.station_rehearsal.sp_mono _ _ _ _ (hx.le_slot (hv.trans_le hw))
  carry r := r.sp_read a b hx hv

theorem base_length (hx : k.Base C p a b F v x) (hw : v ≤ w) (e : k.P.Eval p) :
    e.elength (x w) = e.elength (x v) := by
  obtain ⟨q,hq,u⟩ := (h.frequently_retained.and_eventually (h.cof_shuttle C h.hp F)).exists
  have r := u hq hx.broad hw
  rw [← hx.carry r]
  exact (((r.fast a b).smaller (hx.le hw)).elength e).symm

theorem peel_length (hx : k.Base C p a b F v x) (hy : k.Base C p a b G w y)
    (hh : H.mass ≤ v) {e : k.P.Eval p} (r : P.LRel H e x y) :
    e.elength (x v) ≤ e.elength (k.aper C v p a b H) + e.elength (y w) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u,hu,hv,hw⟩ := (((h.calcL e).rank r hε).and
    ((eventually_ge_atTop v).and (eventually_ge_atTop w))).exists
  have hv' : v ≤ u + H.mass := hv.trans (le_add_of_nonneg_right H.mass_nonneg)
  rw [← h.base_length hx hv' e, ← h.base_length hy hw e,
    ← h.base_length (Base.aper (C := C) (a := a) (b := b) hh) hv' e]
  rw [add_assoc, ← sub_le_iff_le_add']
  exact (sub_le_sub_left (e.elength_mono inf_le_right) _).trans hu

theorem peel_rk (hx : k.Base C p a b F v x) (hy : k.Base C p a b G w y)
    (hh : H.mass ≤ v) (r : ∀ e : k.P.Eval p, P.LRel H e x y) :
    rk (x v) ≤ rk (k.aper C v p a b H) + rk (y w) := by
  have i := (k.P.place p).integrable_elength (k.aper C v p a b H)
  have j := (k.P.place p).integrable_elength (y w)
  have s := h.station_rehearsal
  rw [← s.integral_elength, ← s.integral_elength, ← s.integral_elength,
    ← integral_add i j]
  exact integral_mono ((k.P.place p).integrable_elength _) (i.add j) (fun e =>
    h.peel_length hx hy hh (r e))

theorem lrel_aper (e : k.P.Eval p) (F G) :
    P.LRel F e (fun w => k.aper C w p a b (F+G)) (fun w => k.aper C w p a b G) :=
  (h.calcL e).sp (h.calcG.slot F G C) a b

theorem lrel_seed (e : k.P.Eval p) (F) :
    P.LRel F e (fun w => k.aper C w p a b F) y := by
  have t := h.lrel_aper (C := C) (a := a) (b := b) e F 0
  rw [add_zero] at t
  refine (h.calcL e).mono t (.of_forall fun _ => e.ele_refl _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with w hw
  rw [aper, h.slot_bot C hw, h.station_rehearsal.sp_bot]
  exact e.ele_of_le bot_le

end Rehearsal
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
