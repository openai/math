module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Basic
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
import Mathlib.RingTheory.LocalRing.Pullback

/-!
# Blowup points agreeing to first order

For a local ring R and proper principal Cartier ideal J, R-points downstairs
pulling the center back to J and agreeing modulo J² have lifts to the blowup
agreeing modulo J.

One could show this by charts, but here is an argument using just
the universal property. The two points glue to a point over the local ring

    A = R ×_{R/J} R

by agreement modulo J. Because they even agree modulo J², the center pulls
back for that point to exactly JA, proving that the lifts glue too.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R] {I : X.IdealSheafData}

lemma isCartier_comap_pt {x : X.pt R} (h : PrincipalCartier (I.eval x)) :
    (I.comap x.hom).IsCartier := by
  rw [← ideal_eval]
  exact Sp.isCartier_ideal _ h

lemma IsBlowup.existsUnique_pt {p : Y ⟶ X} (b : I.IsBlowup p) (x : X.pt R)
    (h : PrincipalCartier (I.eval x)) : ∃! y, p.pt y = x :=
  let hc := isCartier_comap_pt h
  ⟨⟨b.lift _ hc⟩, pt.ext (b.lift_fac _ hc), fun _ hy =>
    pt.ext (b.unique hc (congrArg pt.hom hy) (b.lift_fac _ hc))⟩

lemma IsBlowup.pt_unique {p : Y ⟶ X} (b : I.IsBlowup p)
    {x : X.pt R} (h : PrincipalCartier (I.eval x)) {y z : Y.pt R}
    (hy : p.pt y = x) (hz : p.pt z = x) : y = z :=
  (b.existsUnique_pt x h).unique hy hz

open Ideal.Quotient renaming mk → qmk

namespace DoubleAux

variable {J : Ideal R}

private abbrev Dbl (J : Ideal R) : Type u :=
  (qmk J).pullback (qmk J)

private def diag (J : Ideal R) (x : R) : Dbl J := ⟨(x,x), rfl⟩

private abbrev left (J : Ideal R) : Dbl J →+* R :=
  (qmk J).pullbackFst (qmk J)

private abbrev right (J : Ideal R) : Dbl J →+* R :=
  (qmk J).pullbackSnd (qmk J)

private lemma dbl_ext {x y : Dbl J} (hl : left J x = left J y)
    (hr : right J x = right J y) : x = y :=
  Subtype.ext (Prod.ext hl hr)

private lemma divides {t : R} (hj : J = Ideal.span {t})
    {x : Dbl J} (hx : left J x ∈ J) (e : left J x - right J x ∈ J^2) :
    diag J t ∣ x := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (hj.le hx)
  have he2 : J^2 = Ideal.span {t^2} := by rw [hj, Ideal.span_singleton_pow]
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (he2.le e)
  have he : qmk J a = qmk J (a-t*b) := by
    rw [Ideal.Quotient.eq, sub_sub_cancel]
    exact hj.ge (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  refine ⟨⟨(a,a-t*b), he⟩, dbl_ext ha ?_⟩
  change right J x = t*(a-t*b)
  rw [mul_sub, ← mul_assoc, ← sq, ← hb, ← ha, sub_sub_cancel]

private lemma nz {t : R} (ht : t ∈ R⁰) : diag J t ∈ (Dbl J)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  exact dbl_ext (mem_nonZeroDivisors_iff_right.mp ht _ (congrArg (left J) hx))
    (mem_nonZeroDivisors_iff_right.mp ht _ (congrArg (right J) hx))

variable [IsLocalRing R]

private lemma through {x y : X.pt R} {K : Ideal R} (hk : K ≠ ⊤)
    (he : x.map (qmk K) = y.map (qmk K)) :
    ∃ (z : X) (a b : X.Os z →+* R),
      (X.ptOs z).map a = x ∧ (X.ptOs z).map b = y ∧
      ∀ r, a r - b r ∈ K := by
  have := Ideal.Quotient.nontrivial_iff.mpr hk
  have := IsLocalHom.of_surjective (qmk K) Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective (qmk K) Ideal.Quotient.mk_surjective
  have e : y.support = x.support :=
    (y.support_map (qmk K)).symm.trans (by rw [← he, x.support_map])
  refine ⟨_,_,_, x.ptOs_map_evalOs, y.ptOs_map_evalOs' _ e, fun r => ?_⟩
  have : (qmk K).comp x.evalOs = (qmk K).comp (y.evalOs' _ e) :=
    ptOs_map_injective _ (by
      rw [← pt.map_map, ← pt.map_map, pt.ptOs_map_evalOs, pt.ptOs_map_evalOs', he])
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun this r)

private lemma double {x y : X.pt R} (hJ : J ≠ ⊤) (hc : PrincipalCartier J)
    (hx : I.eval x = J) (he : x.map (qmk (J^2)) = y.map (qmk (J^2))) :
    I.eval y = J ∧ ∃ w : X.pt (Dbl J), PrincipalCartier (I.eval w) ∧
      w.map (left J) = x ∧ w.map (right J) = y := by
  have hsq : J^2 ≤ J := Ideal.pow_le_self (by decide)
  obtain ⟨z,a,b,hx',hy',hab⟩ := through (ne_top_of_le_ne_top hJ hsq) he
  let c : X.Os z →+* (Dbl J) := (a.prod b).codRestrict _
    (fun r => Ideal.Quotient.eq.mpr (hsq (hab r)))
  let w := (X.ptOs z).map c
  have wx : w.map (left J) = x := (pt.map_map ..).trans hx'
  have wy : w.map (right J) = y := (pt.map_map ..).trans hy'
  obtain ⟨t,ht,hj⟩ := hc
  let L : Ideal (Dbl J) := Ideal.span {diag J t}
  have pc : PrincipalCartier L := ⟨_, nz ht, rfl⟩
  have hle : I.eval w ≤ L := by
    rw [eval_map, Ideal.map_le_iff_le_comap]
    rw [← hx', eval_map] at hx
    intro r hr
    change c r ∈ L
    exact Ideal.mem_span_singleton.mpr (divides hj (hx.le (Ideal.mem_map_of_mem a hr)) (hab r))
  have hml : L.map (left J) = J := by
    unfold L
    rw [Ideal.map_span, Set.image_singleton]
    exact hj.symm
  have := Ideal.Quotient.nontrivial_iff.mpr hJ
  have := IsLocalHom.of_surjective (qmk J) Ideal.Quotient.mk_surjective
  have : IsLocalRing (Dbl J) := RingHom.isLocalRing_pullback _ _
  have eh : I.eval w = L := by
    refine le_antisymm hle ((pc.le_iff_map hle (left J) (hml.symm ▸ (show PrincipalCartier J
      from ⟨t,ht,hj⟩))).mpr ?_)
    rw [hml, ← eval_map, wx, hx]
  refine ⟨?_, w, eh.symm ▸ pc, wx, wy⟩
  rw [← wy, eval_map, eh]
  unfold L
  rw [Ideal.map_span, Set.image_singleton]
  exact hj.symm

end DoubleAux

open DoubleAux

variable [IsLocalRing R] {J : Ideal R}

/-- The center ideal stays equal to J under a change of the point modulo J². -/
lemma eval_eq_of_mod_sq {x y : X.pt R}
    (hJ : J ≠ ⊤) (hc : PrincipalCartier J) (hx : I.eval x = J)
    (he : x.map (qmk (J^2)) = y.map (qmk (J^2))) :
    I.eval y = J :=
  (double hJ hc hx he).1

/-- A lift modulo J depends only on the point modulo J². -/
lemma IsBlowup.pt_agree {p : Y ⟶ X} (b : I.IsBlowup p)
    {x y : Y.pt R}
    (hJ : J ≠ ⊤) (hc : PrincipalCartier J) (hx : I.eval (p.pt x) = J)
    (he : (p.pt x).map (qmk (J^2)) = (p.pt y).map (qmk (J^2))) :
    x.map (qmk J) = y.map (qmk J) := by
  obtain ⟨hy,w,hw,wx,wy⟩ := double hJ hc hx he
  obtain ⟨v,hv⟩ := (b.existsUnique_pt w hw).exists
  have vx : v.map (left J) = x :=
    b.pt_unique (hx.symm ▸ hc) (by rw [pt.pt_map, hv, wx]) rfl
  have vy : v.map (right J) = y :=
    b.pt_unique (hy.symm ▸ hc) (by rw [pt.pt_map, hv, wy]) rfl
  rw [← vx, ← vy, pt.map_map, pt.map_map]
  exact congrArg v.map (RingHom.pullback_comm_sq _ _)

end AlgebraicGeometry.Scheme.IdealSheafData
