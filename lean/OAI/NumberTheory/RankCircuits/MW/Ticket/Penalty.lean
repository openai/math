/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Cut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
namespace Book

variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X Y Z : C.Obj} {T : C.Obj}

namespace Label
open Ticket

/-- Costing a lattice shrink. -/
structure Drop (a b : B.Label X) (p : G.R) : Prop where
  arrow : b.Arrow a (Hom.id X)
  solid : a.Solid
  nn : 0 ≤ p
  mod_p : p ≼ₐ[B.r] 1
  twist {U} : a.Cheap U → a.d U - b.d U =ₐ[B.r] p * B.len U

/-- Penalty against opponent `V`. -/
def pen (a b : B.Label X) (V U : X.Sub) : G.R :=
  (a.cut U).m (a.cut V ⊔ b.cut ⊤)

@[legal] theorem legal_pen : Legal (@pen G _ C B) := by unfold pen; legal

variable {a b : B.Label X} {U V W : X.Sub}

theorem pen_nn : 0 ≤ₐ[B.r] a.pen b V U := m_nn _ _

theorem pen_mono (h : U ≤ W) : a.pen b V U ≤ₐ[B.r] a.pen b V W :=
  mono_right (a.cut_mono h) _

theorem pen_anti (h : V ≤ W) : a.pen b W U ≤ₐ[B.r] a.pen b V U :=
  diminish _ (lub (a.cut_mono h) le_rfl)


theorem pen_eq (i : U ≤ V) : a.pen b V U =ₐ[B.r] 0 := by
  have h : a.cut U ≤ a.cut V ⊔ b.cut ⊤ := (a.cut_mono i).trans sub₁
  have le : a.pen b V U ≤ₐ[B.r] 0 := le_iff.mp h
  have ge : 0 ≤ₐ[B.r] a.pen b V U := pen_nn
  trop only [le,ge]

theorem delta_cost (h : b.Arrow a (Hom.id X)) (U : X.Sub) :
    (a.cut U).m (b.cut ⊤) =ₐ[B.r] a.d U - b.d U := by
  have g : a.g U - b.g U = a.d U - b.d U := by cash unfold [Label.g]
  have k : (b.cut ⊤).m (a.cut U) =ₐ[B.r] b.g ⊤ - b.g U := by
    simpa [cut] using h.mCut ⊤ U
  have i : a.cut U ⊔ b.cut ⊤ ≤ b.cut ⊤ ⊔ a.cut U := supLE sub₂ sub₁
  have j : b.cut ⊤ ⊔ a.cut U ≤ a.cut U ⊔ b.cut ⊤ := supLE sub₂ sub₁
  trop only [g,k,entropy i,entropy j,a.entropy_cut U,b.entropy_cut ⊤]

namespace Drop

variable {p : G.R}

theorem price (h : a.Drop b p) (u : a.Cheap U) :
    (a.cut U).m (b.cut ⊤) =ₐ[B.r] p * B.len U := by
  trop only [delta_cost h.arrow U,h.twist u]

/-- Non-affordable or not: always patent bound by total fee. -/

theorem bounds (h : a.Drop b p) (U : X.Sub) :
    b.d U ≤ₐ[B.r] a.d U ∧ a.d U - b.d U ≤ₐ[B.r] p * B.len (⊤ : X.Sub) := by
  have i : a.cut U ≤ a.cut ⊤ := a.cut_mono le_top
  trop only [m_nn (a.cut U) (b.cut ⊤),delta_cost h.arrow U,mono_right i (b.cut ⊤),
    h.price h.solid.top]

theorem cheap_iff (h : a.Drop b p) : a.Cheap U ↔ b.Cheap U := by
  trop only [h.bounds U,h.solid.len,h.mod_p]

theorem solid_right (h : a.Drop b p) : b.Solid where
  len := h.solid.len
  upper U := by trop only [(h.bounds U).1,h.solid.upper U]
  top := h.cheap_iff.mp h.solid.top

theorem pen_bound (h : a.Drop b p) (V U : X.Sub) :
    a.pen b V U ≤ₐ[B.r] p * B.len (⊤ : X.Sub) := by
  have i : a.cut U ≤ a.cut ⊤ := a.cut_mono le_top
  have j : a.pen b V U ≤ₐ[B.r] (a.cut ⊤).m (b.cut ⊤) :=
    charge (i.trans sub₁) sub₂
  trop only [j, h.price h.solid.top]

theorem pen_cost (h : a.Drop b p) (v : a.Cheap V) (u : a.Cheap U) (i : V ≤ U) :
    a.pen b V U =ₐ[B.r] p * (B.len U - B.len V) := by
  unfold pen
  rw [mul_sub]
  trop only [split (a.cut_mono i) (b.cut ⊤), h.price u,h.price v]


theorem discount (h : a.Drop b p) (v : a.Cheap V) (u : a.Cheap U) :
    a.pen b V U ≤ₐ[B.r] p * B.leak U V := by
  have j : U ≤ U ⊔ V := le_sup_left
  have i : a.pen b V U ≤ₐ[B.r] a.pen b V (U ⊔ V) := pen_mono j
  rw [leak_sup]
  trop only [i,h.pen_cost v (h.solid.sup u v) le_sup_right]

variable (V) in
theorem lip (h : a.Drop b p) (u : a.Cheap U) (w : a.Cheap W) :
    a.pen b V U - a.pen b V W ≤ₐ[B.r] p * B.leak U W := by
  have d := h.discount w u
  unfold pen at *
  trop only [d, triangle (a.cut U) (a.cut W ⊔ b.cut ⊤) (a.cut V ⊔ b.cut ⊤),
    @charge _ _ _ B _ (a.cut W ⊔ b.cut ⊤) (a.cut V ⊔ b.cut ⊤) (a.cut W)
      _ (supLE sub₁ (sub₂.trans sub₂)) le_rfl]

variable (U) in
theorem lip_opp (h : a.Drop b p) (v : a.Cheap V) (w : a.Cheap W) :
    a.pen b V U - a.pen b W U ≤ₐ[B.r] p * B.leak W V := by
  have d := h.discount v w
  unfold pen at *
  trop only [d, triangle (a.cut U) (a.cut W ⊔ b.cut ⊤) (a.cut V ⊔ b.cut ⊤),
    @charge _ _ _ B _ (a.cut W ⊔ b.cut ⊤) (a.cut V ⊔ b.cut ⊤) (a.cut W)
      _ (supLE sub₁ (sub₂.trans sub₂)) le_rfl]


/-- Discount equals the piece of the grading defect visible after conditioning. -/
theorem defect (h : a.Drop b p) (v : a.Cheap V) (u : a.Cheap U) :
    p * B.leak U V - a.pen b V U =ₐ[B.r]
      (a.cut (U ⊔ V)).m (a.cut U ⊔ a.cut V ⊔ b.cut ⊤) := by
  rw [leak_sup,mul_sub]
  have i : a.cut U ⊔ a.cut V ≤ a.cut (U ⊔ V) :=
    supLE (a.cut_mono le_sup_left) (a.cut_mono le_sup_right)
  unfold pen
  trop only [h.price (h.solid.sup u v), h.price v, split i (b.cut ⊤),
    chain (a.cut U) (a.cut V) (b.cut ⊤)]

theorem close (h : a.Drop b p) (v : a.Cheap V) (u : a.Cheap U)
    (tiny : B.leak U V ≺ₐ[B.r] 1) :
    a.cut U ≤ a.cut V ⊔ b.cut ⊤ := by
  rw [le_iff]
  change a.pen b V U ≤ₐ[B.r] 0
  trop only [tiny, h.mod_p, h.discount v u]

end Drop

/-- A chain-rule charge of incremental penalty to grading defect.
See also the many-edge version of this argument.

`P` entering ticket, `V` opponent, `U` previous, `W` post. -/
theorem charge_inc (i : U ≤ W)
    {P : B.Ticket X} (h : P ≤ a.cut V ⊔ b.cut ⊤) :
    a.pen b V W - a.pen b V U ≤ₐ[B.r]
      (a.cut W).m (P ⊔ a.cut U ⊔ b.cut ⊤) := by
  unfold pen

  have j : P ⊔ a.cut U ⊔ b.cut ⊤ ≤ a.cut U ⊔ (a.cut V ⊔ b.cut ⊤) :=
    supLE (supLE (h.trans sub₂) sub₁) (sub₂.trans sub₂)
  trop only [diminish (a.cut W) j, split (a.cut_mono i) (a.cut V ⊔ b.cut ⊤)]

theorem drop_self (h : a.Solid) : a.Drop a 0 where
  arrow := a.arrow_id
  solid := h
  nn := le_rfl
  mod_p := by trop only
  twist := by intros; trop only

end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
