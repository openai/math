/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Track
public import OAI.NumberTheory.RankCircuits.Rectangle.SectionPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
section
variable {plain : Bool} (z : Plates plain) [SectionPage z]

theorem vx_descent {x y A} (h : z.Pass x y A) :
    Descends (z.V x) (z.V y) (z.track A) :=
  (z.vx_desc h).choose

theorem vx_view {x y A} (h : z.Pass x y A) {s} {a : z.C.Pin s z.w} (ha : a ∈ₕ (z.V x).num) :
    z.vx x y A ((z.V x).view a ha) =
      (z.V y).view (z.C.act (z.track A) a) ((z.vx_descent h).num ha) := by
  rw [(z.vx_desc h).choose_spec, Descends.hom_view]

theorem vx_one {x} (hx : z.Width x) : z.vx x x 1 = Hom.id _ := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view hx.diag, Hom.id_apply, Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _

theorem vx_mul {x y w A B} (h : z.Pass y w A) (j : z.Pass x y B) :
    z.vx x w (A*B) = (z.vx y w A).comp (z.vx x y B) := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view (h.mul j), Hom.comp_apply, z.vx_view j, z.vx_view h, Obj.view_eq,
    z.track_mul h.ok j.ok, act_comp,sub_self]
  exact Zone.zero_mem _

theorem vx_add {x y A B} (h : z.Pass x y A) (j : z.Pass x y B) :
    z.vx x y (A+B) = z.vx x y A + z.vx x y B := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view (h.add j), Hom.add_apply, z.vx_view h, z.vx_view j, Obj.add_view,
    Obj.view_eq,z.track_add h.ok j.ok, act_add_map,sub_self]
  exact Zone.zero_mem _

theorem vx_neg {x y A} (h : z.Pass x y A) :
    z.vx x y (-A) = -(z.vx x y A) := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view h.neg, Hom.neg_apply, z.vx_view h, Obj.neg_view,
    Obj.view_eq, z.track_neg h.ok, act_neg_map,sub_self]
  exact Zone.zero_mem _

theorem vx_zero {x y} (h : z.Pass x y 0) :
    z.vx x y 0 = 0 := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view h, Hom.zero_apply, Obj.view_eq_zero, z.track_zero, act_zero_map]
  exact Zone.zero_mem _

theorem v_mono {x y} (hx : z.Width x) (hy : z.Width y) (h : x ≤ₐ[z.G.v] y) :
    z.v x ≤ z.v y := by
  rcases le_total x y with i|i
  · intro s a ha
    simpa only [z.track_one, act_id] using (z.vx_descent (hx.pass hy (by trop))).num ha
  have r : z.v y ≤ z.v x := by
    intro s a ha
    simpa only [z.track_one, act_id] using (z.vx_descent (hy.pass hx (by trop))).num ha
  apply le_of_eq; symm
  refine Zone.eq_of_le_of_dim_ge r ?_
  rw [← sub_le_sub_iff_right z.den.dim]
  change (z.V x).dim ≤ (z.V y).dim
  rw [z.dim_V_mass hx,z.dim_V_mass hy]
  exact mul_le_mul_of_nonneg_left (by rtrop) z.unit_nonneg

theorem v_eq {x y} (hx : z.Width x) (hy : z.Width y) (h : x =ₐ[z.G.v] y) :
    z.v x = z.v y :=
  le_antisymm (z.v_mono hx hy (by trop)) (z.v_mono hy hx (by trop))

theorem vx_inc_inj {x y} (h : z.Pass x y 1) : (z.vx x y 1).Injective := by
  intro _ a b e
  induction a using Obj.El.ind; induction b using Obj.El.ind
  rw [z.vx_view h,z.vx_view h,Obj.view_eq,z.track_one,act_id,act_id] at e
  exact Obj.view_eq.mpr e

variable {p : HPrime} (hp : z.Has p)
include hp

theorem vy₂_descent {x y A} (h : z.Pass x y A) :
    Descends (z.V₂ x p) (z.V₂ y p) (z.track A) :=
  (z.vy₂_desc hp h).choose

theorem vy₂_view {x y A} (h : z.Pass x y A) {s} {a : z.H.Pin s z.w} (ha : a ∈ₕ (z.V₂ x p).num) :
    z.vy₂ p x y A ((z.V₂ x p).view a ha) =
      (z.V₂ y p).view (z.H.act (z.track A) a) ((z.vy₂_descent hp h).num ha) := by
  rw [(z.vy₂_desc hp h).choose_spec, Descends.hom_view]

theorem vy₂_one {x} (hx : z.Width x) : z.vy₂ p x x 1 = Hom.id _ := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp hx.diag, Hom.id_apply, Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _

theorem vy₂_mul {x y w A B} (h : z.Pass y w A) (j : z.Pass x y B) :
    z.vy₂ p x w (A*B) = (z.vy₂ p y w A).comp (z.vy₂ p x y B) := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp (h.mul j), Hom.comp_apply, z.vy₂_view hp j, z.vy₂_view hp h, Obj.view_eq,
    z.track_mul h.ok j.ok, act_comp,sub_self]
  exact Zone.zero_mem _

theorem vy₂_add {x y A B} (h : z.Pass x y A) (j : z.Pass x y B) :
    z.vy₂ p x y (A+B) = z.vy₂ p x y A + z.vy₂ p x y B := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp (h.add j), Hom.add_apply, z.vy₂_view hp h, z.vy₂_view hp j, Obj.add_view,
    Obj.view_eq,z.track_add h.ok j.ok, act_add_map,sub_self]
  exact Zone.zero_mem _

theorem vy₂_neg {x y A} (h : z.Pass x y A) :
    z.vy₂ p x y (-A) = -(z.vy₂ p x y A) := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp h.neg, Hom.neg_apply, z.vy₂_view hp h, Obj.neg_view,
    Obj.view_eq, z.track_neg h.ok, act_neg_map,sub_self]
  exact Zone.zero_mem _

theorem vy₂_zero {x y} (h : z.Pass x y 0) :
    z.vy₂ p x y 0 = 0 := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp h, Hom.zero_apply, Obj.view_eq_zero, z.track_zero, act_zero_map]
  exact Zone.zero_mem _

end

variable (z : Plates true) [SectionPage z]

theorem dim_v_mass {x} (h : z.Width x) :
    (z.v x).dim = z.unit * z.G.res x :=
  (Zone.dim_obj _).symm.trans (z.dim_V_mass h)

theorem vx_wire {x y A} (h : z.Pass x y A) :
    ∃ e : (z.v x).image (z.track A) ≤ (z.v y),
      z.vx x y A = (z.v x).map (z.v y) (z.track A) e :=
  ⟨(z.vx_descent h).num_image,(z.vx_desc h).choose_spec⟩

theorem vx_val {x y A} (h : z.Pass x y A)
    {s} (a : (z.v x).obj.El s) :
    (z.v y).val (z.vx x y A a) = z.C.act (z.track A) ((z.v x).val a) := by
  obtain ⟨_,eq⟩ := z.vx_wire h
  rw [eq, Zone.val_map]

variable {p : HPrime} (hp : z.Has p)
include hp

theorem vy₂_wire {x y A} (h : z.Pass x y A) :
    ∃ e : (z.red₂ p (z.v x)).image (z.track A) ≤ (z.red₂ p (z.v y)),
      z.vy₂ p x y A = (z.red₂ p (z.v x)).map (z.red₂ p (z.v y)) (z.track A) e :=
  ⟨(z.vy₂_descent hp h).num_image,(z.vy₂_desc hp h).choose_spec⟩

theorem vy₂_val {x y A} (h : z.Pass x y A)
    {s} (a : (z.red₂ p (z.v x)).obj.El s) :
    (z.red₂ p (z.v y)).val (z.vy₂ p x y A a) = z.H.act (z.track A) ((z.red₂ p (z.v x)).val a) := by
  obtain ⟨_,eq⟩ := z.vy₂_wire hp h
  rw [eq, Zone.val_map]

end Plates
end OAI.NumberTheory.RankCircuits.Square
