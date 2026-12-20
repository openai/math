/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Window
public import OAI.NumberTheory.RankCircuits.Tally.Foam
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Foam
open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
variable {x : ℝˢ}

def fraction (k : Setup z) (x : ℝˢ) := z.G.res x / z.G.res k.len

theorem loss_fraction (h : k.Pane x) (Z) :
    k.loss x Z = k.fraction x * Z.dim - (k.source x Z).dim := by
  rw [k.loss_eq h.width, fraction]
  ring

section
theorem fraction_val (h : k.Pane x) (c : z.G.R) :
    (k.fraction x * c).val =ₐ[z.G.v] x * c.val / k.len := by
  unfold fraction
  defoam z.G +sharp only [h]
  ring

private theorem Short.count (h : k.Short x) :
    ∃ n : ℕˢ, k.T.Mod n ∧ 1 ≤ (n:ℝˢ) ∧ (n:ℝˢ)*x ≤ k.len ∧
      k.len/(n:ℝˢ) =ₐ[k.W.v] x := by
  let y := x + k.T.v⁻¹
  have p : 0 < y ∧ k.W.Mod y ∧ k.T.Mod y⁻¹ := by xtrop +zetaDelta only [h]
  have H : x ≤ y ∧ x =ₐ[k.W.v] y := by xtrop +zetaDelta only [h]
  obtain ⟨n,e⟩ : ∃ n : ℕˢ, (n:ℝˢ) ≤ k.len/y ∧ k.len/y < n+1 := by
    have t : 0 ≤ k.len/y := by xtrop only [p]
    generalize k.len/y = u at *
    standardize with t
    exact ⟨_,Nat.floor_le t,Nat.lt_floor_add_one _⟩
  have u : 1 ≤ (n:ℝˢ) ∧ k.T.Mod n ∧ k.W.Tiny (n:ℝˢ)⁻¹ := by xtrop only [p,e]
  have v : (n:ℝˢ)*y ≤ k.len ∧ k.len < (n:ℝˢ)*y + y := by xtrop only [p,e]
  refine ⟨n,u.2.1,u.1,by xtrop only [u,v,H],?_⟩
  xtrop only [u,v,p,H,y/(n:ℝˢ)]

/-- If F gains at least c per step of size x, subject to a cap D over
its initial value, then c cannot beat D times the packing fraction. -/
theorem Short.pack (h : k.Short x) (F : ℝˢ → z.G.R) {c D : z.G.R}
    (step : ∀ a, k.Duo a x → (F a + c).val ≤ₐ[k.T.v] F (a+x))
    (cap : ∀ a, k.Pane a → F a ≤ₐ[k.T.v] (F 0 + D).val)
    (per : k.W.Mod (D.val / k.len)) (l : Legal F := by legal) :
    c.val ≤ₐ[k.W.v] (k.fraction x * D).val := by
  obtain ⟨n,m,pos,fit,tail⟩ := h.count
  have rise : (F 0).val + n*c.val ≤ₐ[k.T.v] F (n*x) := by
    have t := telescope_nat (f := fun j => F (j*x)) (x := c.val) (by trop) m
      (fun i hi => by
        rw [hnatCast_add,hnatCast_one,add_mul,one_mul]
        exact step _ (by xtrop +cash only [h,fit,hi]))
    rwa [hnatCast_zero,zero_mul] at t
  have high := cap (n*x) (by xtrop only [h,pos,fit])
  have low : c.val ≤ₐ[k.T.v] D.val / n := by
    xrtrop -triggers only [pos,rise,high]
  have id : D.val / n = (k.len/n) * (D.val/k.len) := by
    have : k.len ≠ 0 := by trop
    field_simp
  rw [id] at low
  xrtrop only [low,tail,per,fraction_val h.pane D]

end

private theorem room_cross {G : Scale} {κC : HX.Sig G} {C : HX G κC} {A : C.Obj} (U V Z : A.Sub) :
    (U ⊓ Z).dim + (V ⊓ Z).dim ≤ ((U ⊓ V) ⊓ Z).dim + ((U ⊔ V) ⊓ Z).dim := by
  rw [← Sub.dim_inf_add_sup]
  exact add_le_add (Sub.dim_mono (le_inf
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)))
    (Sub.dim_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)))

variable {a y : ℝˢ}

theorem ledge_mono (hx : k.Pane x) (hy : k.Pane y) (le : x ≤ y) :
    k.ledge x ≤ k.ledge y := by
  obtain ⟨v,rfl⟩ := exists_add_of_le le
  have h : k.Duo x v := by xtrop only [hx,hy,le]
  rw [h.slice]; exact le_sup_left

theorem Duo.room (h : k.Duo a x) {Z} (f : k.Fixed Z) :
    (h.wall ⊓ Z).dim =ₐ[k.J.v] (k.source x Z).dim := by
  have e : (h.wall ⊓ h.left.spin.image Z).dim = (k.source x Z).dim := by
    rw [Duo.wall,← Iso.image_inf,Iso.dim_image,h.right.section]
  have t := h.left.spin_fixed f
  generalize h.left.spin.hom.image Z = Y at *
  xrtrop only [t,e, h.wall.leak_inf_le Z h.wall Y, h.wall.leak_inf_le Y h.wall Z,
    h.wall.leak_self,delta_formula Y Z,delta_formula (h.wall ⊓ Z) (h.wall ⊓ Y)]

/-- Convexity of source length by intersection with overlapping windows. -/
theorem source_convex (h : k.Duo a x) (g : k.Duo a y) (le : x ≤ y)
    {Z} (f : k.Fixed Z) :
    ((k.source (a+x) Z).dim + (k.source y Z).dim).val ≤ₐ[k.J.v]
    ((k.source x Z).dim + (k.source (a+y) Z).dim).val := by
  have sub : h.wall ≤ g.wall := Hom.image_mono _ (ledge_mono h.right g.right le)
  have join : k.ledge (a+x) ⊔ g.wall = k.ledge (a+y) := by
    rw [h.slice,g.slice,sup_assoc,sup_eq_right.mpr sub]
  have meet : k.ledge (a+x) ⊓ g.wall = h.wall := by
    rw [h.slice,sup_comm,sup_inf_assoc_of_le _ sub,inf_comm,g.apart,sup_bot_eq]
  have t := room_cross (k.ledge (a+x)) g.wall Z
  rw [join,meet,h.total.section,g.total.section] at t
  xrtrop -triggers only [t,h.room f,g.room f]

theorem source_zero (k : Setup z) (Z) : (k.source 0 Z).dim = 0 := by
  rw [← k.pane_zero.section,k.ledge_zero,bot_inf_eq,Sub.dim_bot]

theorem Short.loss_nonneg (h : k.Short x) {Z} (f : k.Fixed Z) :
    0 ≤ₐ[k.W.v] k.loss x Z := by
  rw [loss_fraction h.pane]
  suffices (k.source x Z).dim ≤ₐ[k.W.v] (k.fraction x * Z.dim).val by
    xrtrop -triggers only [this]
  refine h.pack (fun a => (k.source a Z).dim) (fun a g => ?_) (fun a ha => ?_)
    (by xrtrop only [k.dim_space])
  · have t := source_convex (x := 0) (by xtrop only [g]) g h.1 f
    rw [add_zero,k.source_zero] at t
    xrtrop only [t]
  · rw [k.source_zero,← ha.section]
    xrtrop only [Sub.dim_mono (show k.ledge a ⊓ Z ≤ Z from inf_le_right)]

theorem Duo.fraction (h : k.Duo a x) :
    k.fraction (a+x) = k.fraction a + k.fraction x := by
  rw [Setup.fraction,Setup.fraction,Setup.fraction,← add_div,
    Scale.res_add (by xtrop only [h]) (by xtrop only [h])]

theorem loss_debt (lo : 0 ≤ x) (hi : x ≤ k.W.v) {Z} (f : k.Fixed Z) :
    k.loss x Z ≤ₐ[k.W.v] 2 * (k.debt Z).val := by
  obtain ⟨a,e⟩ : ∃ a : ℝˢ, a + x = k.W.v := ⟨_, sub_add_cancel ..⟩
  have h : k.Duo a x := by xtrop only [lo,hi,e]
  have g : k.Duo a k.W.v := by xtrop only [lo,hi,e]
  have s : k.Short (a+k.W.v) := by xtrop only [lo,hi,e]
  have nn := s.loss_nonneg f
  rw [loss_fraction s.pane,g.fraction] at nn
  rw [debt,loss_fraction h.right,loss_fraction g.right]
  have eq := h.fraction
  have conv := source_convex h g hi f
  rw [e] at conv eq
  rw [eq] at nn ⊢
  xrtrop (tier := 0) only [nn,conv]

end OAI.NumberTheory.RankCircuits.SQ.Setup
