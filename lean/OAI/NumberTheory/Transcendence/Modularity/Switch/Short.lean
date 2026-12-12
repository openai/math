module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Exception
public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Short equations

We standardize on y²=x³−3a x+2b.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open WeierstrassCurve

variable {R S : Type} [CommRing R] [CommRing S]

def raw (a b : R) : WeierstrassCurve R := ⟨0,0,0,-3*a,2*b⟩

def Short (E : EC R) (a b : R) : Prop := E.toWeierstrassCurve = raw a b

instance (a b : R) : (raw a b).IsShortNF := ⟨rfl,rfl,rfl⟩

theorem delta_raw (a b : R) : (raw a b).Δ = dis a b := by
  rw [Δ_of_isShortNF]
  simp [raw, dis]
  ring

theorem realize {a b : R} (h : IsUnit (dis a b)) : ∃ E : EC R, Short E a b := by
  have : (raw a b).IsElliptic := ⟨by rwa [delta_raw]⟩
  exact ⟨⟨raw a b⟩,rfl⟩

namespace Short

section

variable {E : EC R} {a b : R} (h : Short E a b)
include h

theorem unit : IsUnit (dis a b) := by rw [← delta_raw, ← h]; exact E.isUnit_Δ

theorem map (f : R →+* S) : Short (E.map f) (f a) (f b) := by
  rw [Short, EC.map_coe,h]
  simp [WeierstrassCurve.map,raw,map_ofNat]

theorem unique {F : EC R} (g : Short F a b) : E = F := by
  apply EC.coe_injective
  rw [h,g]

theorem affine (x y : R) :
    E.toAffine.Equation x y ↔ y^2 = x^3 - 3*a*x + 2*b := by
  rw [h, Affine.equation_iff]
  simp [toAffine,raw,sub_eq_add_neg]

variable {P : E.Pt}

theorem equation (hp : P.IsAff) : P.y^2 = P.x^3 - 3*a*P.x + 2*b :=
  (h.affine _ _).mp hp.eqn

theorem point {x y : R} (e : y^2 = x^3 - 3*a*x + 2*b) :
    ∃ P : E.Pt, P.IsAff ∧ P.x = x ∧ P.y = y :=
  ⟨E.aff x y ((h.affine x y).mpr e), EC.Pt.rep_aff.mp (E.rep_aff ..)⟩

theorem negY (x y : R) : E.toAffine.negY x y = -y := by
  rw [h]
  simp [Affine.negY,toAffine,raw]

theorem y_neg (hp : P.IsAff) : (-P).y = -P.y := by rw [hp.y_neg,h.negY]

end

variable {K : Type} [Field K]

theorem normalize [CharZero K] (F : EC K) :
    ∃ (E : EC K) (a b : K), Short E a b ∧ Nonempty (E.Iso F) := by
  let := invertibleOfNonzero (by norm_num : (2 : K) ≠ 0)
  let := invertibleOfNonzero (by norm_num : (3 : K) ≠ 0)
  obtain ⟨c,h⟩ := F.exists_variableChange_isShortNF
  let E := c • F
  have : E.toWeierstrassCurve.IsShortNF := h
  refine ⟨E,-E.a₄/3,E.a₆/2,?_,⟨c,rfl⟩⟩
  rw [Short]
  ext <;> simp [raw, a₂_of_isShortNF] <;> ring

variable {E : EC K} {a b : K} {P Q : E.Pt} (h : Short E a b)
include h

theorem ne : a^3 - b^2 ≠ 0 :=
  right_ne_zero_of_mul h.unit.ne_zero

theorem x_eq (hp : P.IsAff) (hq : Q.IsAff) (hx : P.x = Q.x) :
    P = Q ∨ P = -Q := by
  have hy : P.y^2 = Q.y^2 := by rw [h.equation hp,h.equation hq,hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with e|e
  · exact .inl (hp.ext hq hx e)
  · exact .inr (hp.ext hq.neg (hx.trans hq.x_neg.symm) (e.trans (h.y_neg hq).symm))

variable [CharZero K]

theorem j_eq : E.j * (a^3 - b^2) = 1728*a^3 := by
  have hc : E.c₄ = 144*a := by rw [h,c₄_of_isShortNF]; simp [raw]; ring
  have hd : E.Δ = 1728 * (a^3 - b^2) := by rw [h,delta_raw]; rfl
  have eq : E.j * E.Δ = E.c₄^3 := by
    rw [j,← coe_Δ',mul_comm _ (E.c₄^3),mul_assoc]
    simp [E.isUnit_Δ.ne_zero]
  rw [hc,hd] at eq
  linear_combination eq/1728

theorem two (hp : P.IsAff) : 2 • P = 0 ↔ P.y = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg]
  constructor
  · intro he
    have e : P.y = -P.y := (congrArg EC.Pt.y he).trans (h.y_neg hp)
    linear_combination e/2
  · exact fun e => hp.ext hp.neg hp.x_neg.symm (by rw [h.y_neg hp,e,neg_zero])

theorem double (hp : P.IsAff) {m : K}
    (hm : 2*m*P.y = 3*(P.x^2 - a)) :
    (2 • P).IsAff ∧ (2 • P).x = m^2 - 2*P.x ∧
      (2 • P).y = -P.y - m*((2 • P).x - P.x) := by
  classical
  have hy : P.y ≠ 0 := by
    have := h.equation hp
    intro e
    apply h.ne
    grobner
  have hn : P.y ≠ E.toAffine.negY P.x P.y := by
    rw [h.negY]
    intro e
    apply hy
    linear_combination e/2
  have hs : E.toAffine.slope P.x P.x P.y P.y = m := by
    rw [Affine.slope_of_Y_ne rfl hn, div_eq_iff (sub_ne_zero.mpr hn),h.negY]
    have hs₀ : E.toAffine = (raw a b).toAffine := congrArg toAffine h
    rw [hs₀]
    simp [toAffine,raw]
    linear_combination -hm
  have hd := EC.Pt.isAff_iff.mpr ((h.two hp).not.mpr hy)
  have e (R : E.Pt) (hr : R.IsAff) :
      E.affineEquiv R = .some R.x R.y (Affine.equation_iff_nonsingular.mp hr.eqn) := by
    exact (congrArg E.affineEquiv hr.aff.symm).trans (E.affineEquiv_aff ..)
  have eq := map_nsmul E.affineEquiv 2 P
  rw [e _ hd,e _ hp] at eq
  conv_rhs at eq => rw [two_smul,Affine.Point.add_self_of_Y_ne hn]
  obtain ⟨hx,hw⟩ := Affine.Point.some.inj eq
  rw [hs] at hx hw
  refine ⟨hd, ?_, ?_⟩
  · rw [hx,h]
    simp [Affine.addX,toAffine,raw]
    ring
  · rw [hw,Affine.addY,h.negY,Affine.negAddY,hx]
    ring

theorem tangent (hp : P.IsAff) (hd : (2 • P).IsAff) :
    ∃ m, 2*m*P.y = 3*(P.x^2 - a) ∧
      (2 • P).x = m^2 - 2*P.x ∧ (2 • P).y = -P.y - m*((2 • P).x - P.x) := by
  have hy := (h.two hp).not.mp hd.ne_zero
  let m := 3*(P.x^2 - a)/(2*P.y)
  have e : 2*m*P.y = 3*(P.x^2 - a) := by unfold m; field_simp
  exact ⟨m,e,(h.double hp e).2⟩

theorem tangent_three (hp : P.IsAff) (ht : 3 • P = 0) :
    ∃ m, 2*m*P.y = 3*(P.x^2 - a) ∧ 3*P.x = m^2 := by
  have hd : 2 • P = -P := by
    rw [← add_eq_zero_iff_eq_neg]
    exact (succ_nsmul P 2).symm.trans ht
  obtain ⟨m,e,hx,_⟩ := h.tangent hp (hd.symm ▸ hp.neg)
  rw [hd,hp.x_neg] at hx
  exact ⟨m,e,by linear_combination hx⟩

theorem line3 (hp : P.IsAff) (ht : 3 • P = 0) : Line3 a b P.x := by
  obtain ⟨m,e,r⟩ := h.tangent_three hp ht
  have := h.equation hp
  unfold Line3
  grobner

omit h [CharZero K] in
theorem four_five (ht : 5 • P = 0) : 2 • (2 • P) = -P := by
  rw [← add_eq_zero_iff_eq_neg, ← mul_smul]
  exact (succ_nsmul P 4).symm.trans ht

omit h [CharZero K] in
theorem aff_double (hp : P.IsAff) (ht : 5 • P = 0) : (2 • P).IsAff := by
  rw [EC.Pt.isAff_iff]
  intro he
  simpa [he,hp.ne_zero] using (four_five ht).symm

omit [CharZero K] in
theorem x_double_ne (hp : P.IsAff) (ht : 5 • P = 0) : (2 • P).x ≠ P.x := by
  intro he
  have hd := aff_double hp ht
  apply hd.ne_zero
  rw [two_smul,add_eq_zero_iff_eq_neg, ← four_five ht]
  rcases h.x_eq hd hp he with e|e
  · rw [e,e]
  · rw [e, smul_neg,e,neg_neg]

theorem cycle (hp : P.IsAff) (ht : 5 • P = 0)
    {t : K} (he : t^3 - 3*a*t + 2*b = 0) :
    Cycle (3*t) (3*(t^2-a)) (P.x-t) ((2 • P).x-t) := by
  let A := 3*t
  let B := 3*(t^2-a)
  have key {R : E.Pt} (hr : R.IsAff) (hd : (2 • R).IsAff) :
      ((R.x-t)^2-B)^2 = 4*((R.x-t)*((2 • R).x-t))*((R.x-t)^2+A*(R.x-t)+B) := by
    obtain ⟨m,e,hx,_⟩ := h.tangent hr hd
    have := h.equation hr
    unfold A B
    rw [hx]
    grobner
  have hd := aff_double hp ht
  refine ⟨fun e => h.x_double_ne hp ht (sub_left_inj.mp e).symm, key hp hd, ?_⟩
  have eq := key hd ((four_five ht).symm ▸ hp.neg)
  rw [four_five ht,hp.x_neg,mul_comm ((2 • P).x-t)] at eq
  exact eq

theorem root (hp : P.IsAff) (ht : 2 • P = 0) :
    P.x^3 - 3*a*P.x + 2*b = 0 := by rw [← h.equation hp,(h.two hp).mp ht]; ring

open Exceptional

theorem rich (hj : Transcendental ℚ E.j)
    (hp : P.IsAff) (ht : 2 • P = 0)
    (f : ZMod 5 × ZMod 5 →+ E.Pt) (hf : Function.Injective f) : Rich K := by
  have hr := h.root hp ht
  have hz := trans_z hj (at_two h.ne h.j_eq hr rfl rfl).2
  let p : ZMod 5 × ZMod 5 := (1,0)
  let q : ZMod 5 × ZMod 5 := (0,1)
  have ap : (f p).IsAff := EC.Pt.isAff_iff.mpr (fun e => (by decide : p ≠ 0)
    (hf (e.trans (map_zero f).symm)))
  have aq : (f q).IsAff := EC.Pt.isAff_iff.mpr (fun e => (by decide : q ≠ 0)
    (hf (e.trans (map_zero f).symm)))
  have tp : 5 • f p = 0 := by rw [← map_nsmul, show 5 • p = 0 from by decide, map_zero]
  have tq : 5 • f q = 0 := by rw [← map_nsmul, show 5 • q = 0 from by decide, map_zero]
  have g (r : ZMod 5 × ZMod 5) (ar : (f r).IsAff) (n : p ≠ r) (m : p ≠ -r) :
      (f p).x - P.x ≠ (f r).x - P.x := by
    intro e
    rcases h.x_eq ap ar (sub_left_inj.mp e) with e|e
    · exact n (hf e)
    · exact m (hf (e.trans (map_neg f r).symm))
  apply rich_of_cycles hz (h.cycle ap tp hr) (h.cycle aq tq hr)
  · exact g q aq (by decide) (by decide)
  · rw [← map_nsmul]
    exact g _ (by rw [map_nsmul]; exact aff_double aq tq) (by decide) (by decide)

end Short
end OAI.NumberTheory.Transcendence.Modularity.Switch
