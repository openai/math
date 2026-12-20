/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Desk.Align
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Span
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [C.Compact]
variable {t : Roof G} {W : Curve C H t} [W.Graded]
variable {X Y Z : C.Obj}

namespace Desk
open scoped Bounds
variable {D : Desk W}

namespace Label

open Tally

/-- Lattice modification precision suffices after normalization. -/
def Enough (D : Desk W) (s : Scale) : Prop :=
  s.Mod D.r ∧ s.Mod D.mult

/-- Lattice modification, supported at a single prime. -/
def Belt (A B : D.Label X) (p : G.R) (s : Scale) (v : HPrime) : Prop :=
  0 ≤ p ∧ p ≼ₐ[D.r] 1 ∧ B.frame = A.frame ∧
  ∃ i, A.a.Shrink B.a i s ∧
    (∀ w ∈ t.pays, w ≠ v → (i w).Surjective) ∧
    ∀ U, D.mult * A.a.fee i U =ₐ[D.r] p * D.len U


variable {A B B' : D.Label X}
variable {c p q : G.R} {s : Scale} {v w : HPrime}
variable {i : ∀ v, B.hot v ⟶ₕ A.hot v} {j : ∀ v, B'.hot v ⟶ₕ A.hot v}

theorem Belt.flow (h : A.Belt B p s v) (hs : Enough D s) : B.Flow A (Hom.id X) := by
  obtain ⟨_,_,e,i,l,_⟩ := h
  rw [Flow,dress_eq _ _ _ (Hom.id X) (by simp [e])]
  rtrop -triggers only [l.pole_zero,hs.1,hs.2]

theorem shrink_ok (l : A.a.Shrink B.a i s) (e : B.frame = A.frame) (U) :
    B.Ok U ↔ A.Ok U := by
  rw [ok_iff,ok_iff,e]
  exact l.mod_degree _

theorem shrink_raw (l : A.a.Shrink B.a i s) (hs : Enough D s)
    (e : B.frame = A.frame) {U} (u : A.Ok U) :
    B.raw U =ₐ[D.r] A.raw U - D.mult * A.a.fee i (A.frame.image U) := by
  rw [raw,e,raw,← mul_sub]
  have x := l.degree ((A.ok_iff U).mp u)
  rtrop -triggers only [x.mul_left hs.2,hs.1]


theorem Belt.align (h : A.Belt B p s v) (hs : Enough D s) : A.Align B (.refl X) (-p) := by
  obtain ⟨_,m,e,i,l,_,f⟩ := h
  refine ⟨by trop only [m],fun U => ?_,fun {U} u => ?_⟩
  · rw [Iso.image_refl,shrink_ok l e]
  · rw [Iso.image_refl]
    have k := f (A.frame.image U)
    rw [len_iso] at k
    rw [neg_mul]
    trop -triggers only [k,shrink_raw l hs e u]

def anti (X : C.Obj) := (Hom.id X).pair (-Hom.id X)

omit [C.Compact] in
theorem anti_leak (U V V' : X.Sub) :
    ((anti X).image U).leak (V.prod V') = U.leak (V ⊓ V') := by
  rw [Hom.leak_image,show (anti X).preimage (V.prod V') = V ⊓ V' by ext; simp [anti]]


theorem anti_fee (li : Legal i) (lj : Legal j)
    (apart : ∀ w ∈ t.pays, (i w).Surjective ∨ (j w).Surjective)
    (T : (X ×ₕ X).Sub) :
    A.a.fee i ((anti X).preimage T) + A.a.fee j ((anti X).preimage T) ≤
    (A.a ×ᵥ A.a).fee (fun w => (i w).prod (j w)) T := by
  unfold Bundle.fee
  focus_sum +ae
  intro w hw
  let U := (anti X).preimage T
  have hw' := t.only hw
  have inc : (anti _).image (A.a.red w U) ≤ (A.a ×ᵥ A.a).red w T :=
    ((A.a.arrow_id.pair A.a.arrow_id.neg).red hw' U).trans
      ((A.a ×ᵥ A.a).red_mono hw' (Hom.image_le.mpr le_rfl))
  unfold Bundle.wear
  rw [Bundle.range_prod_eq]
  refine le_trans ?_ (Sub.leak_mono_left inc _)
  rw [anti_leak]
  rcases apart w hw with h|h <;> simp [h.range,U]

theorem anti_pre (A : D.Label X) (T) :
    (anti X).preimage ((A.product A).frame.image T) =
    A.frame.image ((anti X).preimage T) := by
  apply A.frame.symm.image_inj.mp
  rw [Iso.symm_image_image,A.frame.image_symm]
  ext x
  simp only [Hom.mem_preimage]
  rw [show anti X (A.frame x) = (A.product A).frame (anti X x) by simp [anti]]
  rw [Iso.apply_mem_image]

theorem product_frame {A B B' : D.Label X} (h : B.frame = A.frame) (h' : B'.frame = A.frame) :
    (B.product B').frame = (A.product A).frame := by ext <;> simp [h,h']

theorem anti_raw
    (l : A.Belt B p s v) (r : A.Belt B' q s w) (hs : Enough D s) (ne : v ≠ w)
    (a : A.Balanced c) (T : (X ×ₕ X).Sub) :
    (B.product B').raw T ≤ₐ[D.r]
      c * D.len T - (p+q) * D.len ((anti X).preimage T) := by
  classical
  obtain ⟨_,pm,eb,i,L,u,f⟩ := l
  obtain ⟨_,qm,eb',j,R,u',g⟩ := r
  have k := a.product a
  by_cases h : (A.product A).Ok T
  · have low := mul_le_mul_of_nonneg_left (anti_fee L.legal_i R.legal_i
      (fun x hx => if hv : x = v then Or.inr (u' x hx (by rw [hv]; exact ne))
        else Or.inl (u x hx hv)) ((A.product A).frame.image T)) D.mult_pos.le

    rw [anti_pre,mul_add] at low
    have fees := (f (A.frame.image ((anti X).preimage T))).add (g (A.frame.image ((anti X).preimage T)))
    rw [len_iso, ← add_mul] at fees
    have z := shrink_raw (A:=A.product A) (B:=B.product B') (L.prod R) hs
      (product_frame eb eb') h
    rw [sub_eq_add_neg]
    rw [sub_eq_add_neg] at z
    refine z.le.trans ((k.upper T).add ?_)
    have le := fees.symm.le.trans (.of_le low)
    change - (D.mult * (A.a ×ᵥ A.a).fee (fun w => (i w).prod (j w)) ((A.product A).frame.image T)) ≤ₐ[D.r] _
    trop -triggers only [le]
  · have h' : ¬(B.product B').Ok T :=
      fun k => h ((shrink_ok (A:=A.product A) (B:=B.product B') (L.prod R)
        (product_frame eb eb') T).mp k)
    exact .of_le ((B.product B').not_ok h' _ (by
      rtrop only [pm,qm,a.price,a.len_mod ((anti X).preimage T),k.len_mod T]))

def seam (X : C.Obj) := ((Hom.id X).copair (Hom.id X)).ker

theorem seam_eq : seam X = (anti X).image ⊤ := by
  ext x
  rw [Hom.mem_image]
  simp only [seam,Hom.mem_ker]
  constructor
  · intro h
    simp at h
    refine ⟨x.fst,by simp,?_⟩
    simp [anti,El.ext_iff,neg_eq_iff_add_eq_zero,h]
  · rintro ⟨y,_,rfl⟩
    simp [anti]

theorem anti_inj : (anti X).Injective := by
  intro s x y h; exact (by simpa [anti] using congrArg El.fst h)

theorem seam_len : D.len (seam X) = D.len (⊤ : X.Sub) := by
  rw [seam_eq,len,len,anti_inj.dim_image]

theorem seam_pre (D : Desk W) (T : (X ×ₕ X).Sub) :
    D.len (⊤ : X.Sub) - D.len ((anti X).preimage T) ≤ D.delta (seam X) T := by
  have h := (seam X).leak_le_delta T
  rw [seam_eq,Hom.leak_image,Sub.leak,top_inf_eq] at h
  rw [seam_eq,len,len,delta,← sub_div]
  exact div_le_div_of_nonneg_right h D.unit_pos.le


theorem anti_bound
    (l : A.Belt B p s v) (r : A.Belt B' q s w) (hs : Enough D s) (ne : v ≠ w)
    (a : A.Balanced c) :
    (B.product B').deg (seam X) ≤ₐ[D.r] (c-(p+q)) * D.len (⊤ : X.Sub) := by
  obtain ⟨T,h⟩ := (B.product B').recovery (seam X)
  have sl : |c| + p + q ≤ D.slope := by trop only [l.2.1,r.2.1,a.price]
  have lip : c * D.len T - (p+q) * D.len ((anti X).preimage T) -
      D.slope * D.delta (seam X) T ≤ (c-(p+q)) * D.len (⊤ : X.Sub) := by
    have d := D.len_delta (seam X) T
    rw [seam_len] at d
    cash only [sl,d,seam_pre D T,l.1,r.1]
  unfold Reaches at h
  trop only [h,(B.product B').bump_nn, anti_raw l r hs ne a T, lip]


abbrev tag (A : D.Label X) : D.book.Label X := A

@[legal] theorem legal_tag : Legal (fun {X} => @tag G _ C _ H _ t W _ X D) := by
  change Legal (fun {X} (A : D.Label X) => A)
  legal

theorem belt_crt
    (l : A.Belt B p s v) (r : A.Belt B' q s w) (hs : Enough D s) (ne : v ≠ w)
    (a : A.Balanced c) :
    A.tag.CRT B.tag B'.tag := by
  refine Book.Label.crt_from_diag (l.flow hs) (r.flow hs) ?_
  change (B.product B').deg (seam X) ≤ₐ[D.r] B.deg ⊤ + B'.deg ⊤ - A.deg ⊤
  trop +ring only [a.vol,(a.align (l.align hs)).vol,(a.align (r.align hs)).vol,
    anti_bound l r hs ne a]


theorem Balanced.solid (a : A.Balanced c) : A.tag.Solid where
  len := a.len
  upper U := by
    change (max (A.deg U) 0) ≼ₐ[D.r] 1
    trop only [a.bound U, a.price, a.len_mod U]
  top := by
    change A.deg ⊤ ≼ₐ[D.r] 1
    trop only [a.vol, a.price, a.len]

/-- Shrinkage cost for tickets. -/
theorem drop (a : A.Balanced c) (tint : B.Tint A q)
    (flow : B.Flow A (Hom.id X))
    (nn : 0 ≤ p) (m : p ≼ₐ[D.r] 1)
    (cost : q =ₐ[D.r] p) :
    A.tag.Drop B.tag p where
  arrow := flow
  solid := a.solid
  nn := nn
  mod_p := m
  twist {U} hu := by
    have e := tint.eq ((tint.cheap U).mpr hu)
    change A.deg U - B.deg U =ₐ[D.r] p * D.len U
    trop only [e,cost.mul_right (a.len_mod U)]

end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
