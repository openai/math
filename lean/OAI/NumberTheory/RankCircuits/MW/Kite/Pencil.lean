/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Kite.Split
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Pencil

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Book.Label
open Split
variable (a b : V.Aut)
variable {B : Book C} {A : B.Label V} {p : G.R}

theorem cut_up (X : V.Flag) (t) :
    (up a b X).cut t = hi a.hom b.hom (X.cut t) := by
  rw [hi_eq]; rfl

theorem cut_down (X : V.Flag) (t) :
    (down a b X).cut t = lo a.hom b.hom (X.cut t) := by
  rw [lo_eq, Iso.preimage_eq, Iso.preimage_eq]; rfl

namespace Pencil
variable {a b} (h : A.Pencil a.hom b.hom p)
include h

theorem up_cost (U) :
    (hi a.hom b.hom U).dim - U.dim = ((ratio a b).image U).leak U := by
  rw [h.hi_fee,h.leak_ratio U _ (ratio_id a b)]

theorem down_cost (U) :
    U.dim - (lo a.hom b.hom U).dim = ((ratio a b).image U).leak U := by
  cash only [h.dim U,h.up_cost U]

theorem up_close (X : V.Flag) :
    (a.move X).d₁ (up a b X) = X.leak (ratio a b).hom X := by
  layer t
  rw [cut_up,Iso.cut_move,Sub.leak_eq,Sub.leak_eq]
  have le : a.image (X.cut t) ≤ hi a.hom b.hom (X.cut t) := by rw [hi_eq];exact le_sup_right
  rw [sup_of_le_right le,sup_of_le_left le,Iso.dim_image,sub_self,zero_add]
  exact h.up_cost _

theorem down_close (X : V.Flag) :
    (a.symm.move X).d₁ (down a b X) = X.leak (ratio a b).hom X := by
  layer t
  rw [cut_down,Iso.cut_move,Sub.leak_eq,Sub.leak_eq]
  have le : lo a.hom b.hom (X.cut t) ≤ a.symm.image (X.cut t) := by
    rw [lo_eq,← a.preimage_eq]; exact inf_le_right
  rw [sup_of_le_left le,sup_of_le_right le,Iso.dim_image,sub_self,add_zero]
  exact h.down_cost _

theorem split_loss (X Y : V.Flag) (f : V ⟶ₕ V)
    (fa : f.comp a.hom = a.hom.comp f)
    (fb : f.comp b.hom = b.hom.comp f) :
    (down a b X).leak f (down a b Y) + (up a b X).leak f (up a b Y)
      ≤ 2 * X.leak f Y := by
  layer t
  rw [cut_down,cut_down,cut_up,cut_up]
  exact h.contraction _ _ f fa fb

theorem price_size : 0 ≤ p ∧ p ≼ₐ[B.r] 1 :=
  let ⟨_,_,d,_⟩ := h.price
  ⟨d.nn,d.mod_p⟩

theorem split_cost (H : Levy V)
    (normed : V.dim = B.unit)
    (rate : ∀ U, A.d U =ₐ[B.r] -H.rate U)
    {X : V.Flag} {r}
    (hx : X.box r) (pos : 0 ≤ r) (m : r ≼ₐ[B.r.val] 1) (cheap : H.cost X ≼ₐ[B.r] 1) :
    H.cost (down a b X) + H.cost (up a b X) ≤ₐ[B.r]
      2 * (H.cost X + p * (X.leak (ratio a b).hom X / V.dim)) := by
  let L := Levy.loss (ratio a b).hom
  rw [← Levy.loss_cost]
  let f := fun U =>
    H.rate (lo a.hom b.hom U) + H.rate (hi a.hom b.hom U) -
      2 * (H.rate U + p * L.rate U)
  have lo_bot : lo a.hom b.hom ⊥ = ⊥ := by simp [lo_eq]
  have lo_top : lo a.hom b.hom ⊤ = ⊤ := by simp [lo_eq]
  have hi_bot : hi a.hom b.hom ⊥ = ⊥ := by simp [hi_eq]
  have hi_top : hi a.hom b.hom ⊤ = ⊤ := by simp [hi_eq]
  have fb : f ⊥ = 0 := by simp [f,lo_bot,hi_bot]
  have ft : f ⊤ = 0 := by simp [f,lo_top,hi_top]
  have eq :
      H.cost (down a b X) + H.cost (up a b X) -
      2 * (H.cost X + p * L.cost X) = X.lift f := by
    unfold Levy.cost; layer t
    rw [cut_down,cut_up,Flag.cut_zero]
    split <;> simp [f,lo_bot,lo_top,hi_bot,hi_top]
  change _ ≤ₐ[B.r] 2 * (H.cost X + p * L.cost X)
  suffices e : X.lift f ≤ₐ[B.r] 0 by trop -triggers only [e,eq]
  apply H.test_le hx pos m cheap f fb ft
  intro U
  obtain ⟨g,c⟩ := h.cost U
  have len : B.len (⊤ : V.Sub) = 1 := by
    rw [len,Sub.dim_top,normed,div_self B.unit_pos.ne']
  rw [len,mul_one] at g
  have l := rate (lo a.hom b.hom U)
  have r := rate (hi a.hom b.hom U)
  unfold f
  constructor
  · trop -triggers only [rate U,l,r,g,h.price_size,L.nn U]
  · intro u
    have fee : B.leak (b.image U) (a.image U) = L.rate U := by
      rw [Book.leak,h.leak_ratio U _ (ratio_id a b), ← normed]
      rfl
    obtain ⟨_,_,e⟩ := c (by trop -triggers only [rate U,u])
    rw [fee] at e
    trop +ring -triggers only [rate U,l,r,e]

end Pencil
end Book.Label
end OAI.NumberTheory.RankCircuits.MW
