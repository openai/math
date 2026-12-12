module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Divisor
public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilDef

/-!
# Divisor of a chord

We use Mathlib's ideal identities for multiplication of point
ideals on the cubic. Mapping to local rings and taking orders gives
the desired divisor formulas at finite points (including all
coincidence cases). At infinity we compute pole orders directly.
-/

@[expose] public section
noncomputable section
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {k : Type} [Field k] {E : EC k}

section

variable {R S : Type} [CommRing R] [CommRing S] {i : k →+* R} {j : k →+* S}
  {P : (E.map i).Pt} {Q : (E.map j).Pt} {f : R →+* S}

lemma SpecTo.x (e : E.SpecTo i P j Q f) (h : P.IsAff) : f P.x = Q.x :=
  e.elim (h.x_map _).symm

lemma SpecTo.y (e : E.SpecTo i P j Q f) (h : P.IsAff) : f P.y = Q.y :=
  e.elim (h.y_map _).symm

lemma SpecTo.atY (e : E.SpecTo i P j Q f) (h : P.AtY) : Q.AtY :=
  e.elim (h.map _)

lemma SpecTo.u (e : E.SpecTo i P j Q f) (h : P.AtY) : f P.u = Q.u :=
  e.elim (h.u_map _).symm

end

lemma Pt.local_aff {P : E.Pt} (h : P ≠ 0) : P.localPt.IsAff :=
  P.spec_reduce.aff_iff.mp (Pt.isAff_iff.mpr h)


lemma Pt.reduce_inc (P : E.Pt) (a : k) : P.reduce (P.inc a) = a :=
  RingHom.congr_fun P.spec_reduce.base a

lemma Pt.reduce_param (P : E.Pt) : P.reduce P.param = 0 :=
  (P.delta_reduce.zero_iff P.delta_na).mp rfl

open Classical in
/-- Point divisor. -/
def atom (P : E.Pt) : E.Pt → ℤ := fun Q => if Q = P then 1 else 0


namespace Chord

variable (E : EC k)

local notation "o"  => (0 : E.Pt)
local notation "i" => algebraMap k E.K

lemma atInfinity :
    ∃ u : (o).Oˣ,
      (o).uniform.val ^ 2 * E.η.x = (o).incK u ∧
      (o).uniform.val ^ 3 * E.η.y = (o).incK u := by
  have e : E.SpecTo _ (o).delta _ E.η (o).incK := by
    simpa only [Pt.map_zero, sub_zero] using (o).delta_spec (E.spec_K (o).center)
  have ha : E.η.IsAff := by
    by_contra h
    exact (o).ne_generic (((Pt.zero_center_iff ..).mpr h).symm.trans E.atPt_η)
  obtain ⟨u,hu⟩ := Pt.unit_of_not (o).delta_na
  have ht : (o).uniform.val = E.η.t := e.t (o).delta_y
  refine ⟨u, ?_⟩
  rw [ht, hu, e.u (o).delta_y]
  exact ⟨(e.atY (o).delta_y).t_pow_x ha, (e.atY (o).delta_y).t_pow_y ha⟩


lemma of_pole (n : ℕ) (a : E.K) (b : (o).O)
    (he : (o).uniform.val ^ n * a = (o).incK b) (hb : (o).reduce b ≠ 0) :
    ∃ g : E.FK, g.val = a ∧ divisor g 0 = -n := by
  obtain ⟨u,rfl⟩ := isUnit_of_map_unit (o).reduce _ hb.isUnit
  refine ⟨(o).unit u - n • (o).uniform, ?_, by simp [Pt.divisor_uniform, Pt.divisor_unit]⟩
  rw [FK.val_sub, FK.val_nsmul, div_eq_iff (pow_ne_zero _ (o).uniform.ne), mul_comm, he]
  rfl


lemma vert (a : k) :
    ∃ g : E.FK, g.val = E.η.x - i a ∧ divisor g 0 = -2 := by
  obtain ⟨u,h,-⟩ := atInfinity E
  apply of_pole E 2 _ (u - (o).param ^ 2 * (o).inc a)
  · rw [map_sub, map_mul, map_pow, Pt.incK_inc, mul_sub, h]
    rfl
  · simpa [Pt.reduce_param] using (u.isUnit.map (o).reduce).ne_zero


lemma line (a b c : k) :
    ∃ g : E.FK, g.val = E.η.y - i b - i c * (E.η.x - i a) ∧ divisor g 0 = -3 := by
  obtain ⟨u,hx,hy⟩ := atInfinity E
  apply of_pole E 3 _ (u - (o).param ^ 3 * (o).inc b -
    (o).inc c * ((o).param * u - (o).param ^ 3 * (o).inc a))
  · rw [mul_sub, mul_sub, mul_left_comm _ (i c), mul_sub, hy,
      show (o).uniform.val ^ 3 * E.η.x = (o).uniform.val * (o).incK u from by rw [← hx]; ring]
    simp only [map_sub, map_mul, map_pow, Pt.incK_inc]
    rfl
  · simpa [Pt.reduce_param] using (u.isUnit.map (o).reduce).ne_zero


open WeierstrassCurve Affine CoordinateRing Polynomial

variable {E}

structure LocalMap (R : E.Pt) where
  ne : R ≠ 0
  f : Chart.A E →+* R.O
  inc (a) : f (Chart.inc E a) = R.inc a
  x : f (Chart.x E) = R.localPt.x
  y : f (Chart.y E) = R.localPt.y

lemma local_nonempty {R : E.Pt} (h : R ≠ 0) : Nonempty (LocalMap R) := by
  obtain ⟨f,hf,hx,hy⟩ := Chart.exists_map E _ _ _ (Pt.local_aff h).eqn
  exact ⟨⟨h, f, RingHom.congr_fun hf, hx, hy⟩⟩


namespace LocalMap

variable {R : E.Pt} (l : LocalMap R)

def Order (I : Ideal (Chart.A E)) (n : ℤ) : Prop :=
  ∃ (g : E.FK) (a : R.O), R.incK a = g.val ∧ I.map l.f = Ideal.span {a} ∧ divisor g R = n

variable {l}

lemma Order.unique {I m n} (h : l.Order I m) (h' : l.Order I n) : m = n := by
  obtain ⟨_,_,ha,e,rfl⟩ := h
  obtain ⟨_,_,hb,d,rfl⟩ := h'
  exact R.divisor_associated (Ideal.span_singleton_eq_span_singleton.mp (e.symm.trans d)) ha hb

lemma Order.mul {I J m n} (h : l.Order I m) (h' : l.Order J n) :
    l.Order (I * J) (m+n) := by
  obtain ⟨g,a,ha,e,rfl⟩ := h
  obtain ⟨k',b,hb,d,rfl⟩ := h'
  exact ⟨g+k',a*b, by simp [ha,hb],
    by rw [Ideal.map_mul,e,d,Ideal.span_singleton_mul_span_singleton], by simp⟩

variable (l)

lemma XClass_image (a) :
    l.f (XClass E.toAffine a) = R.localPt.x - R.inc a := by
  rw [XClass, map_sub C, map_sub, map_sub, ← l.x, ← l.inc]
  rfl

lemma YClass_image (b) :
    l.f (YClass E.toAffine (C b)) = R.localPt.y - R.inc b := by
  rw [YClass, map_sub, map_sub, ← l.y, ← l.inc]
  rfl


lemma line_image (a b c) :
    l.f (YClass E.toAffine (linePolynomial a b c)) =
      R.localPt.y - R.inc b - R.inc c * (R.localPt.x - R.inc a) := by
  rw [YClass, linePolynomial, ← l.x, ← l.y, ← l.inc, ← l.inc, ← l.inc,
    sub_sub, add_comm (l.f (Chart.inc E b))]
  simp only [map_add, map_sub, map_mul]
  rfl

open IsLocalRing

lemma point {P : E.Pt} (h : P.IsAff) :
    l.Order (XYIdeal E.toAffine P.x (C P.y)) (atom P R) := by
  have hr := Pt.local_aff l.ne
  unfold Order atom
  rw [XYIdeal, Ideal.map_span, Set.image_pair, XClass_image, YClass_image]
  let I := Ideal.span {R.localPt.x - R.inc P.x, R.localPt.y - R.inc P.y}
  have iff : I ≤ maximalIdeal _ ↔ R = P := by
    simp only [I, ← R.ker_reduce, Ideal.span_le, Set.pair_subset_iff,
      SetLike.mem_coe, RingHom.mem_ker, map_sub, Pt.reduce_inc, R.spec_reduce.x hr,
      R.spec_reduce.y hr, sub_eq_zero]
    exact ⟨fun e => (Pt.isAff_iff.mpr l.ne).ext h e.1 e.2, by rintro rfl; exact ⟨rfl,rfl⟩⟩
  split
  next e =>
    refine ⟨R.uniform, R.param, rfl, ?_, R.divisor_uniform⟩
    rw [R.span_param]
    refine le_antisymm (iff.mpr e) (R.quot_test I ?_)
    subst P

    rw [← Pt.map_map]
    refine (hr.map _).ext ((h.map R.inc).map _) ?_ ?_
    · rw [hr.x_map, (h.map R.inc).x_map, h.x_map, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · rw [hr.y_map, (h.map R.inc).y_map, h.y_map, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
  next e =>
    refine ⟨0,1,by simp,?_,by simp⟩
    rw [Ideal.span_singleton_one]
    exact not_ne_iff.mp (fun ne => e (iff.mp (le_maximalIdeal ne)))

end LocalMap


/-- Realizing a polynomial on the affine chart, with control at infinity. -/
structure OnChart (p : Chart.A E) (v : E.Pt → k) (n : ℤ) (g : E.FK) : Prop where
  frac {R} (l : LocalMap (E := E) R) : R.incK (l.f p) = g.val
  value {R} (l : LocalMap (E := E) R) : R.reduce (l.f p) = v R
  pole : divisor g 0 = n

namespace OnChart

variable {p : Chart.A E} {v : E.Pt → k} {n : ℤ} {g : E.FK}

lemma values (h : OnChart p v n g) : Values g v := by
  filter_upwards [eventually_cofinite_ne (0 : E.Pt)] with R hR
  obtain ⟨l⟩ := local_nonempty hR
  exact ⟨_,h.frac l,h.value l⟩

lemma order (h : OnChart p v n g) {R} (l : LocalMap R) :
    l.Order (Ideal.span {p}) (divisor g R) :=
  ⟨g,_,h.frac l,by rw [Ideal.map_span, Set.image_singleton],rfl⟩

end OnChart


lemma vertical (E : EC k) (a : k) :
    ∃ g, OnChart (XClass E.toAffine a) (fun R => R.x - a) (-2) g := by
  obtain ⟨g,e,d⟩ := vert E a
  refine ⟨g,fun {R} l => ?_,fun {R} l => ?_,d⟩
  · rw [l.XClass_image,map_sub,Pt.incK_inc,(E.spec_K _).x (Pt.local_aff l.ne),e]
  · rw [l.XClass_image,map_sub,Pt.reduce_inc,R.spec_reduce.x (Pt.local_aff l.ne)]
    rfl

lemma slant (E : EC k) (a b c : k) :
    ∃ g, OnChart (YClass E.toAffine (linePolynomial a b c))
      (fun R => R.y - b - c * (R.x-a)) (-3) g := by
  obtain ⟨g,e,d⟩ := line E a b c
  refine ⟨g,fun {R} l => ?_,fun {R} l => ?_,d⟩
  · simp only [l.line_image,map_sub,map_mul,Pt.incK_inc,e]
    rw [(E.spec_K _).x (Pt.local_aff l.ne),(E.spec_K _).y (Pt.local_aff l.ne)]
  · simp only [l.line_image,map_sub,map_mul,Pt.reduce_inc]
    rw [R.spec_reduce.x (Pt.local_aff l.ne),R.spec_reduce.y (Pt.local_aff l.ne)]
    rfl


open Classical

variable {P Q : E.Pt}

lemma ns (h : P.IsAff) : E.toAffine.Nonsingular P.x P.y :=
  equation_iff_nonsingular.mp h.eqn

lemma eq_some (h : P.IsAff) : E.affineEquiv P = .some P.x P.y (ns h) :=
  (congrArg E.affineEquiv h.aff.symm).trans (E.affineEquiv_aff ..)

abbrev ideal (P : E.Pt) := XYIdeal E.toAffine P.x (C P.y)

lemma vert_ideal (hP : P.IsAff) (hQ : Q.IsAff) (h : P+Q = 0) :
    ideal P * ideal Q = XIdeal E.toAffine P.x := by
  have e : Q = -P := by rw [eq_neg_iff_add_eq_zero, add_comm, h]
  have d := congrArg E.affineEquiv e
  rw [eq_some hQ, map_neg, eq_some hP, Point.neg_some, Point.some.injEq] at d
  rw [ideal,ideal,d.1,d.2,mul_comm]
  exact XYIdeal_neg_mul (ns hP)


lemma line_ideal (hP : P.IsAff) (hQ : Q.IsAff) (h : (P+Q).IsAff) :
    XIdeal E.toAffine (P+Q).x * (ideal P * ideal Q) =
    YIdeal E.toAffine (linePolynomial P.x P.y (E.toAffine.slope P.x Q.x P.y Q.y)) * ideal (P+Q) := by
  have d := map_add E.affineEquiv P Q
  rw [eq_some h, eq_some hP, eq_some hQ] at d
  have hxy : ¬ (P.x = Q.x ∧ P.y = E.toAffine.negY Q.x Q.y) := by
    rintro ⟨hx,hy⟩
    rw [Point.add_of_Y_eq hx hy] at d
    cases d
  rw [Point.add_some hxy, Point.some.injEq] at d
  unfold ideal
  rw [d.1,d.2]
  exact XYIdeal_mul_XYIdeal hP.eqn hQ.eqn hxy


end Chord

open Chord

@[simp] lemma atom_self (P : E.Pt) : atom P P = 1 := by simp [atom]

lemma atom_ne {P Q : E.Pt} (h : Q ≠ P) : atom P Q = 0 := ite_eq_right h

lemma exists_chord (P Q : E.Pt) :
    ∃ g : E.FK, Values g (E.chordQuot P Q) ∧
      divisor g = atom P + atom Q - atom (P+Q) - atom 0 := by
  classical
  unfold chordQuot
  by_cases hor : P = 0 ∨ Q = 0
  · refine ⟨0,by simp only [ite_eq_left hor]; exact Values.zero,?_⟩
    rcases hor with rfl|rfl <;> simp
  simp only [ite_eq_right hor]
  obtain ⟨hp,hq⟩ := not_or.mp hor
  have hP := Pt.isAff_iff.mpr hp
  have hQ := Pt.isAff_iff.mpr hq
  by_cases h : P+Q = 0
  · simp only [h, ite_true]
    obtain ⟨g,hg⟩ := vertical E P.x
    refine ⟨g,hg.values,funext fun R => ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply]
    obtain rfl|ne := eq_or_ne R 0
    · rw [hg.pole,atom_ne (Ne.symm hp),atom_ne (Ne.symm hq),atom_self]
      rfl
    obtain ⟨l⟩ := local_nonempty ne
    have hord : l.Order (Chord.ideal P * Chord.ideal Q) _ := (l.point hP).mul (l.point hQ)
    rw [vert_ideal hP hQ h] at hord
    rw [atom_ne ne, sub_zero, sub_zero]
    exact (hg.order l).unique hord

  · simp only [ite_eq_right h]
    obtain ⟨g,hg⟩ := vertical E (P+Q).x
    obtain ⟨f,hf⟩ := slant E P.x P.y (E.toAffine.slope P.x Q.x P.y Q.y)
    refine ⟨f-g,hf.values.sub hg.values,funext fun R => ?_⟩
    simp only [map_sub, Pi.add_apply, Pi.sub_apply]
    obtain rfl|ne := eq_or_ne R 0
    · rw [hf.pole,hg.pole,atom_ne (Ne.symm hp),atom_ne (Ne.symm hq),atom_ne (Ne.symm h),atom_self]
      rfl
    obtain ⟨l⟩ := local_nonempty ne
    have hS := Pt.isAff_iff.mpr h
    have e : divisor g R + (atom P R + atom Q R) = divisor f R + atom (P+Q) R :=
      ((hg.order l).mul ((l.point hP).mul (l.point hQ))).unique
        ((line_ideal hP hQ hS).symm ▸ (hf.order l).mul (l.point hS))
    rw [atom_ne ne]
    omega

end OAI.NumberTheory.Transcendence.Modularity.EC
