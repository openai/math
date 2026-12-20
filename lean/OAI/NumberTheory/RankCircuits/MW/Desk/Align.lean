/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Desk.Balance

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

section
variable (A : D.Label X)

/-- Raw affordable at WC precision. -/
@[trop_unfold] def Ok (U : X.Sub) : Prop :=
  t.r.Mod (A.raw U)

theorem ok_iff (U) : A.Ok U ↔ t.r.Mod (A.a.d (A.frame.image U)) := by
  unfold Ok raw; rtrop -triggers only [D.mult_good]

theorem ok_top : A.Ok ⊤ := by
  rw [ok_iff,Hom.image_top,Iso.range_eq]
  exact A.a.mod_vol t.fast

theorem ok (U) (h : A.raw U ≼ₐ[D.r] 1) : A.Ok U := by rtrop only [h]

theorem not_ok {U} (h : ¬ A.Ok U) (x : G.R) (small : t.r.Mod x) : A.raw U ≤ x := by
  unfold Ok raw at h
  unfold raw
  rtrop -triggers only [h,small,D.mult_good,A.a.d_upper (A.frame.image U)]

end

/-- Change of label with (possible) change of frame and change of price `p`. -/
structure Align (A B : D.Label X) (i : X.Aut) (p : G.R) : Prop where
  price : p ≼ₐ[D.r] 1
  ok (U) : A.Ok U ↔ B.Ok (i.image U)
  eq {U} : A.Ok U → B.raw (i.image U) =ₐ[D.r] A.raw U + p * D.len U


variable {A B C₀ : D.Label X} {i j : X.Aut} {p q c e : G.R}

theorem Align.symm (a : A.Align B i p) : B.Align A i.symm (-p) where
  price := by trop only [a.price]
  ok U := by rw [a.ok,i.image_symm_image]
  eq {U} u := by
    have v : A.Ok (i.symm.image U) := by rwa [a.ok,i.image_symm_image]
    have h := a.eq v
    rw [i.image_symm_image,len_iso] at h
    rw [neg_mul]
    trop only [h]

theorem Align.trans (a : A.Align B i p) (b : B.Align C₀ j q) :
    A.Align C₀ (i.trans j) (p+q) where
  price := by trop only [a.price,b.price]
  ok U := by rw [Iso.image_trans,a.ok,b.ok]
  eq {U} u := by
    rw [Iso.image_trans,add_mul]
    have h := b.eq ((a.ok U).mp u)
    rw [len_iso] at h
    trop only [h,a.eq u]

theorem flow_align
    (f : A.Flow B i) (g : B.Flow A i.symm) : A.Align B i 0 := by
  have e U : B.raw (i.image U) =ₐ[D.r] A.raw U :=
    AlmostLE.antisymm
      (by simpa [raw_bot] using g.raw_image (i.image U))
      (by simpa [raw_bot] using f.raw_image U)
  exact ⟨by trop only, fun U => by rtrop only [e U], fun {U} _ => by simpa using e U⟩


theorem Align.update (a : A.Align B i p) (l : D.len (⊤ : X.Sub) ≼ₐ[D.r] 1)
    (pq : p =ₐ[D.r] q) : A.Align B i q where
  price := by trop only [pq,a.price]
  ok := a.ok
  eq {U} u := by
    have : D.len U ≼ₐ[D.r] 1 := by trop only [D.len_nn U,D.len_top U,l]
    trop only [a.eq u,pq.mul_right this]

theorem Balanced.align (h : A.Balanced c) (a : A.Align B i p) : B.Balanced (c+p) where
  len := h.len
  price := by trop only [h.price,a.price]
  upper U := by
    by_cases u : B.Ok U
    · have x := a.symm.eq u
      rw [neg_mul] at x
      have y := h.upper (i.symm.image U)
      rw [len_iso] at y
      rw [add_mul]; trop only [x,y]
    · exact .of_le (B.not_ok u _ (by rtrop only [h.price,a.price,h.len_mod U]))
  top := by
    have x := a.eq A.ok_top
    rw [Hom.image_top,i.range_eq] at x
    rw [add_mul]; trop only [x,h.top]

/-- Re-clipped comparison. -/
structure Tint (A B : D.Label X) (p : G.R) : Prop where
  cheap (U) : A.deg U ≼ₐ[D.r] 1 ↔ B.deg U ≼ₐ[D.r] 1
  eq {U} : A.deg U ≼ₐ[D.r] 1 → B.deg U =ₐ[D.r] A.deg U + p * D.len U


def Still (A : D.Label X) (i : X.Aut) : Prop :=
  ∀ U, A.raw U ≼ₐ[D.r] 1 → D.slope * D.delta U (i.image U) =ₐ[D.r] 0

theorem still_refl (A : D.Label X) : A.Still (.refl X) := by
  intro U _
  rw [Iso.image_refl,delta_self,mul_zero]; trop only

theorem Still.symm (s : A.Still i) (h : A.Balanced c) (a : A.Align B i p) :
    B.Still i.symm := by
  intro U u
  have z := a.symm.eq (B.ok U u)
  have y : A.raw (i.symm.image U) ≼ₐ[D.r] 1 := by trop only [z,u,h.len_mod U,a.price]
  simpa only [i.image_symm_image,D.delta_comm _ U] using s _ y

private theorem one_way (h : A.Balanced c) (k : B.Balanced e)
    (a : A.Align B i p) (s : A.Still i)
    {U} (u : A.deg U ≼ₐ[D.r] 1) :
    B.deg U ≼ₐ[D.r] 1 ∧ A.deg U + p * D.len U ≤ₐ[D.r] B.deg U := by
  obtain ⟨V,v⟩ := A.recovery U
  have hv := h.recovery u v
  have y := B.reclip U (i.image V)
  have z := a.eq (A.ok V hv.2.2)
  have l : D.len U =ₐ[D.r] D.len V := by trop only [hv,D.len_delta U V]
  have g := mul_le_mul_of_nonneg_left (D.triangle U V (i.image V)) D.slope_nn
  rw [mul_add] at g

  have le : A.deg U + p * D.len U ≤ₐ[D.r] B.deg U := by
    unfold Reaches at v
    trop -triggers only [v,y,z,l.mul_left a.price,g,s V hv.2.2,k.bump,h.bump]
  exact ⟨by trop only [le,u,k.bound U,k.price,k.len_mod U,a.price],le⟩

theorem Align.tint (a : A.Align B i p) (h : A.Balanced c) (s : A.Still i) :
    A.Tint B p := by
  have k := h.align a
  have r := s.symm h a
  refine ⟨fun U => ⟨fun u => (one_way h k a s u).1,fun u => (one_way k h a.symm r u).1⟩,?_⟩
  intro U u
  have x := one_way h k a s u
  have y := one_way k h a.symm r x.1
  rw [neg_mul] at y
  trop only [x,y]


theorem Tint.symm (a : A.Tint B p) : B.Tint A (-p) where
  cheap U := (a.cheap U).symm
  eq {U} u := by
    rw [neg_mul]
    trop only [a.eq ((a.cheap U).mpr u)]

theorem Tint.trans (a : A.Tint B p) (b : B.Tint C₀ q) : A.Tint C₀ (p+q) where
  cheap U := (a.cheap U).trans (b.cheap U)
  eq {U} u := by
    rw [add_mul]
    trop only [a.eq u,b.eq ((a.cheap U).mp u)]

end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
