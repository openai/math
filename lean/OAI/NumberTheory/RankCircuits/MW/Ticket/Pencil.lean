/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Span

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

variable {f g : X ⟶ₕ X} {a : B.Label X} {p : G.R}

/-- Pencil of price `p`. First operator a unit. -/
structure Pencil (a : B.Label X) (f g : X ⟶ₕ X) (p : G.R) : Prop where
  bij : f.Bijective
  commute : f.comp g = g.comp f
  price : ∃ l r, a.Drop l p ∧ r.Drop a p ∧
    l.Arrow (a.prod a) ((-g).pair f) ∧
    (a.prod a).Arrow r (f.copair g) ∧
    r.cut ⊤ ≤ (a.prod a).send ⊤ (f.copair g)

def lo (f g : X ⟶ₕ X) (U : X.Sub) :=
  ((-g).pair f).preimage (U.prod U)

def hi (f g : X ⟶ₕ X) (U : X.Sub) :=
  (f.copair g).image (U.prod U)

@[legal] theorem legal_lo : Legal (@lo G _ C) := by unfold lo; legal
@[legal] theorem legal_hi : Legal (@hi G _ C) := by unfold hi; legal

theorem hi_eq (U) : hi f g U = g.image U ⊔ f.image U := by
  ext
  simp [hi,hx_mem,El.exists_pair]

  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,rfl⟩; exact ⟨y,hy,x,hx,add_comm ..⟩
  · rintro ⟨y,hy,x,hx,rfl⟩; exact ⟨x,y,⟨hx,hy⟩,add_comm ..⟩

theorem lo_eq (U) : lo f g U = g.preimage U ⊓ f.preimage U := by ext; simp [lo]

theorem lo_mono : Monotone (lo f g) := by
  intro U V i
  rw [lo_eq,lo_eq]
  exact inf_le_inf (g.preimage_mono i) (f.preimage_mono i)

theorem hi_mono : Monotone (hi f g) := by
  intro U V i
  rw [hi_eq,hi_eq]
  exact sup_le_sup (g.image_mono i) (f.image_mono i)

namespace Pencil

theorem surj (h : a.Pencil f g p) : (f.copair g).Surjective := by
  intro _ x
  obtain ⟨y,rfl⟩ := h.bij.2 x
  exact ⟨y.pair 0,by simp⟩

theorem inj (h : a.Pencil f g p) : ((-g).pair f).Injective := by
  intro _ x y e
  exact h.bij.1 (by simpa using congrArg El.snd e)

theorem exactness (h : a.Pencil f g p) :
    ((-g).pair f).range = (f.copair g).ker := by
  have i : ((-g).pair f).range ≤ (f.copair g).ker := by
    intro o z hz
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hz
    have k : f (g x) = g (f x) := by
      simpa using congrArg (fun w : X ⟶ₕ X => w x) h.commute
    simp [k]

  apply Sub.eq_of_le_of_dim_ge i
  have k := (f.copair g).dim_ker_add_range
  rw [h.surj.range] at k
  simp at k
  have j := h.inj.dim_image ⊤
  rw [Hom.image_top, Sub.dim_top] at j
  cash

theorem dim (h : a.Pencil f g p) (U : X.Sub) :
    (lo f g U).dim + (hi f g U).dim = 2 * U.dim := by
  unfold lo hi
  rw [← h.inj.dim_image (((-g).pair f).preimage (U.prod U)), Hom.image_preimage, h.exactness,
    inf_comm, Hom.dim_inf_ker_add_image, Sub.dim_prod]
  cash

theorem hi_fee (h : a.Pencil f g p) (U : X.Sub) :
    (hi f g U).dim - U.dim = (g.image U).leak (f.image U) := by
  rw [hi_eq,Sub.leak_eq,h.bij.1.dim_image]

theorem leak_ratio (h : a.Pencil f g p) (U : X.Sub) (q : X ⟶ₕ X) (eq : f.comp q = g) :
    (g.image U).leak (f.image U) = (q.image U).leak U := by
  rw [←eq, Hom.image_comp, h.bij.1.leak_image]

theorem leak (h : a.Pencil f g p) (U : X.Sub) :
    B.len (hi f g U) - B.len (lo f g U) = 2 * B.leak (g.image U) (f.image U) := by
  cash [h.dim U,h.hi_fee U] unfold [len,Book.leak]


theorem contraction (h : a.Pencil f g p)
    (U V : X.Sub) (t : X ⟶ₕ X) (tf : t.comp f = f.comp t) (tg : t.comp g = g.comp t) :
    (t.image (lo f g U)).leak (lo f g V) + (t.image (hi f g U)).leak (hi f g V)
    ≤ 2 * (t.image U).leak V := by
  rw [Hom.leak_image,Hom.leak_image,Hom.leak_image]
  let A := U ⊓ t.preimage V
  have l : lo f g A ≤ lo f g U ⊓ t.preimage (lo f g V) := by
    refine le_inf (lo_mono inf_le_left) ?_
    rw [lo_eq,lo_eq]
    intro o x hx
    simp [A] at hx ⊢
    rw [← Hom.comp_apply, ← Hom.comp_apply]
    rw [←tf, ←tg]
    simpa using And.intro hx.1.2 hx.2.2
  have r : hi f g A ≤ hi f g U ⊓ t.preimage (hi f g V) := by
    refine le_inf (hi_mono inf_le_left) ?_
    rw [hi_eq,hi_eq]
    apply sup_le
    · rw [← Hom.image_le, ← Hom.image_comp, tg, Hom.image_comp]
      exact le_trans (g.image_mono (Hom.image_le.mpr inf_le_right)) le_sup_left
    · rw [← Hom.image_le, ← Hom.image_comp, tf, Hom.image_comp]
      exact le_trans (f.image_mono (Hom.image_le.mpr inf_le_right)) le_sup_right
  cash only [h.dim A,h.dim U,Sub.dim_mono l,Sub.dim_mono r] unfold [Sub.leak]


theorem cost (h : a.Pencil f g p) (U : X.Sub) :
    (2 * a.d U ≤ₐ[B.r] a.d (lo f g U) + a.d (hi f g U) + p * B.len (⊤ : X.Sub)) ∧
    (a.Cheap U → a.Cheap (lo f g U) ∧ a.Cheap (hi f g U) ∧
      2 * a.d U ≤ₐ[B.r]
        a.d (lo f g U) + a.d (hi f g U) + p * (2 * B.leak (g.image U) (f.image U))) := by
  obtain ⟨l,r,L,R,j,q,s⟩ := h.price
  have budget : (a.prod a).d ⊤ ≤ₐ[B.r] l.d ⊤ + r.d ⊤ := by
    have e := a.d_prod a ⊤ ⊤
    rw [max_prod] at e
    trop only [e,L.twist L.solid.top,R.twist R.solid.top]
  have k : 2 * a.d U ≤ₐ[B.r] l.d (lo f g U) + r.d (hi f g U) := by
    unfold lo hi
    trop only [complex j q h.exactness h.surj s budget (U.prod U),a.d_prod a U U]
  constructor
  · trop only [k, (L.bounds (lo f g U)).1,(R.bounds (hi f g U)).2]
  intro c
  obtain ⟨cl,cr⟩ : l.Cheap (lo f g U) ∧ r.Cheap (hi f g U) := by
    trop only [k,c,L.solid_right.upper (lo f g U),R.solid.upper (hi f g U)]
  have ca := L.cheap_iff.mpr cl
  refine ⟨ca, R.cheap_iff.mp cr, ?_⟩
  rw [←h.leak, mul_sub]
  trop only [k,L.twist ca,R.twist cr]

end Pencil
end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
