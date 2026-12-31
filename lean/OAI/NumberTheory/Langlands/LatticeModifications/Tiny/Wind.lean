module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Opera
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Horizontal visibility range

Widths white in the horizontal frame are in range. This is true for
both the unary and the filled peak tag, since the positive-aperture
increment is paying more than the overhead.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}

theorem extend_white {F : Face} {x : F → ℚ} (h : ∀ i, 0 < x i) :
    F.White (F.extend x) := by
  refine ⟨F.supports_extend _, Face.extend_nonneg (fun i => (h i).le), ?_⟩
  intro r hr
  obtain ⟨⟨_,k⟩,hk,rfl⟩ := Finset.mem_image.mp hr
  exact ⟨k, by rw [Face.extend_apply,dite_eq_left hk]; exact h _⟩

theorem white_ray (h : ∀ i, 0 < x.H i) {b : ℚ} (hb : 0 < b) :
    x.F.White (b • step x) := by
  rw [step, ← map_smul]
  exact extend_white (fun i => mul_pos hb (h i))

namespace Opera

variable (o : Opera x y v U w)
include o

theorem east {b : ℚ} (hb : 0 < b) : x.F.White (b • step x) :=
  white_ray o.ready.fits.saddle.pos_x hb

theorem west {b : ℚ} (hb : 0 < b) : y.F.White (b • step y) :=
  white_ray o.ready.fits.saddle.pos_y hb

theorem live {x' : Qty} (h : x.F.White x') :
    x.edict.head.live x' 0 := by
  apply o.ready.fits.saddle.left.source.live_hor h.supports h.nonneg
  rintro rfl
  obtain ⟨_,hr⟩ := Face.slots_nonempty o.ready.nonempty_left
  obtain ⟨_,g⟩ := h.positive _ hr
  exact (lt_irrefl _ g)

def extraWidth (o : Opera x y v U w) (a : ℚ) :=
  w.satellite.width + o.load a

theorem total (z : Qty) (a : ℚ) :
    z + o.extraWidth a =
      (z + (o.L*a) • step x) + (o.L*a) • step y := by
  rw [extraWidth,load,o.clear.pure_y,sub_smul]
  abel

theorem total_ray (b a : ℚ) :
    b • step x + o.extraWidth a =
      filled x y o.L a b := by
  rw [total, filled, add_smul]

theorem clear_width {x' : Qty} {a : ℚ}
    (h : x.F.White x') (ha : 0 < a) :
    v.head.live (x' + o.extraWidth a) (yaw v a) := by
  rw [o.total, yaw]
  have e : Sway.limitHom _ (Sway.const v.U a) = a := by simp
  have hw := (o.west (mul_pos o.pos ha)).supports
  have hx : x.P.ledger.live (x' + (o.L*a) • step x - (o.L*a) • step x) 0 := by
    rw [add_sub_cancel_right]
    exact o.live h
  have g := o.ready.fits.saddle.unary
    (e.symm ▸ ha : 0 < Sway.limitHom _ (Sway.const v.U a))
    (by rw [e,mul_comm]; exact mul_lt_mul_of_pos_right o.ahead ha)
    hx hw le_rfl
  rwa [map_zero, add_zero] at g

end Opera

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
