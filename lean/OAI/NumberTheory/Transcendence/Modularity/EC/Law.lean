module

public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth

public import OAI.NumberTheory.Transcendence.Modularity.EC.StalkTest
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

/-!
# Group structure

We use Mathlib's results on the polynomial formulas, working geometrically
on the reduced universal base. The polynomial addition formula works
off the diagonal. To get around its indeterminacy in constructing the
morphism, we let an auxiliary translating point vary.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open PSpace WeierstrassCurve WeierstrassCurve.Projective

variable {R S : Type} [CommRing R] [CommRing S]
variable {K L : Type} [Field K] [Field L]

namespace Pt

section Field

variable {E : EC K}

/-- The correspondence with Mathlib points. -/
def proj (P : E.Pt) : E.toProjective.Point :=
  ⟨(nonsingularLift_iff _).mpr P.exists_rep.choose_spec.nonsingular⟩

theorem proj_eq_iff {P : E.Pt} {v} : P.proj.point = ⟦v⟧ ↔ P.Rep v := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := Quotient.eq.mp h.symm
    exact e ▸ P.exists_rep.choose_spec.unit_smul u
  · intro h
    exact Quotient.eq.mpr (h.plane.exists_unit_smul P.exists_rep.choose_spec.plane)

lemma Rep.proj {P : E.Pt} {v} (h : P.Rep v) : P.proj.point = ⟦v⟧ :=
  proj_eq_iff.mpr h


@[simp] lemma proj_zero : (0 : E.Pt).proj = 0 := Point.ext rep_zero.proj

lemma proj_injective : Function.Injective (proj (E := E)) := by
  intro P Q e
  obtain ⟨v,hv⟩ := Q.exists_rep
  exact (proj_eq_iff.mp ((congrArg Point.point e).trans hv.proj)).unique hv

lemma proj_surjective : Function.Surjective (proj (E := E)) := by
  classical
  intro Q
  obtain ⟨A,rfl⟩ := (Point.toAffineAddEquiv E.toProjective).symm.surjective Q
  rcases A with _ | ⟨x,y,h⟩
  · exact ⟨0,proj_zero⟩
  · exact ⟨_, Point.ext (E.rep_aff x y h.1).proj⟩

lemma affine_x_exists [IsAlgClosed K] (E : EC K) (x : K) : ∃ y, E.toAffine.Equation x y := by
  let p : Polynomial K := Polynomial.X^2 + Polynomial.C (E.a₁ * x + E.a₃) * Polynomial.X -
    Polynomial.C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
  have hdeg : p.natDegree = 2 := by unfold p; compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.mp
    (by omega)).ne'
  refine ⟨y, (Affine.equation_iff ..).mpr ?_⟩
  simp [Polynomial.IsRoot,p] at hy
  linear_combination hy


lemma twoTorsion_ne (E : EC K) : E.twoTorsionPolynomial.toPoly ≠ 0 := by
  intro h
  have h := (Cubic.toPoly_eq_zero_iff _).mp h
  have ha : (4 : K) = 0 := congrArg Cubic.a h
  have hb : E.b₂ = 0 := congrArg Cubic.b h
  have hd : E.b₆ = 0 := congrArg Cubic.d h
  have hc : E.b₄ = 0 := by
    simpa [ha,hb] using E.b_relation.symm
  exact E.isUnit_Δ.ne_zero (by simp [Δ,hb,hc,hd])

lemma Rep.neg_proj {P Q : E.Pt} {v} (h : P.Rep v) (e : Q.proj = -P.proj) :
    Q.Rep (E.toProjective.neg v) := by
  rw [← proj_eq_iff,e,Point.neg_point,h.proj,negMap_eq]

lemma Rep.add_proj {P Q Z : E.Pt} {v w} (h : P.Rep v) (h' : Q.Rep w)
    (e : Z.proj = P.proj + Q.proj) : Z.Rep (E.toProjective.add v w) := by
  rw [← proj_eq_iff,e,Point.add_point,h.proj,h'.proj,addMap_eq]


lemma eval_twoTorsion {x y : K} (h : E.toAffine.Equation x y) :
    E.twoTorsionPolynomial.toPoly.eval x = (2*y + E.a₁*x + E.a₃) ^ 2 := by
  simp [Cubic.toPoly,twoTorsionPolynomial,b₂,b₄,b₆]
  linear_combination -4 * (Affine.equation_iff ..).mp h

lemma eval_twoTorsion_zero {P : E.Pt} (hp : P.IsAff) (h : P.proj = -P.proj) :
    E.twoTorsionPolynomial.toPoly.eval P.x = 0 := by
  have e := hp.rep.neg_proj h
  rw [neg,negY_eq] at e
  have he := (rep_aff.mp e).2.2
  rw [eval_twoTorsion hp.eqn]
  apply pow_eq_zero_iff (by decide) |>.mpr
  linear_combination he

lemma exists_aux [IsAlgClosed K] (P : E.Pt) :
    ∃ T : E.Pt, P.proj ≠ T.proj ∧ P.proj ≠ -T.proj ∧ T.proj ≠ -T.proj := by
  obtain ⟨N,e⟩ := proj_surjective (-P.proj)
  obtain ⟨x,hx,hp,hn⟩ :
      ∃ x, E.twoTorsionPolynomial.toPoly.eval x ≠ 0 ∧ x ≠ P.x ∧ x ≠ N.x := by
    by_contra h
    apply mul_ne_zero (twoTorsion_ne E)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero P.x) (Polynomial.X_sub_C_ne_zero N.x))
    apply Polynomial.funext
    intro x
    simp [sub_eq_zero]
    by_contra g
    exact h ⟨x,(not_or.mp g).1,not_or.mp (not_or.mp g).2⟩

  obtain ⟨y,hy⟩ := affine_x_exists E x
  refine ⟨E.aff x y hy, fun h => hp ?_, fun h => hn ?_, fun h => hx ?_⟩
  · rw [proj_injective h,x_aff]
  · rw [proj_injective (e.trans (neg_eq_iff_eq_neg.mpr h)),x_aff]
  · simpa using eval_twoTorsion_zero (isAff_aff ..) h


lemma Rep.add_of_ne {P Q Z : E.Pt} {v w} (h : P.Rep v) (h' : Q.Rep w)
    (e : Z.proj = P.proj + Q.proj) (hne : P.proj ≠ Q.proj) :
    Z.Rep (E.toProjective.addXYZ v w) := by
  have hn : ¬ v ≈ w :=
    (h.eq_iff h').not.mp (fun he => hne (congrArg _ he))
  rw [← add_of_not_equiv hn]
  exact h.add_proj h' e

lemma addXYZ_vanish {v w : Fin 3 → K} (E : EC K) (h : w ≈ v) :
    E.toProjective.addXYZ v w = 0 := by
  obtain ⟨u,rfl⟩ := h
  have hzero : E.toProjective.addXYZ v v = 0 := by
    rw [addXYZ_self]
    funext i; fin_cases i <;> rfl
  change E.toProjective.addXYZ v ((u : K) • v) = 0
  simpa [hzero] using E.toProjective.addXYZ_smul v v 1 (u : K)

end Field

section Local

variable [IsLocalRing R] [_root_.IsReduced R] {E : EC R}


omit [IsLocalRing R] in
lemma zero_of_field (r : R)
    (h : ∀ {L : Type} [Field L] (i : R →+* L), i r = 0) : r = 0 := by
  change r ∈ (0 : Ideal R)
  rw [← nilradical_eq_zero, nilradical, Ideal.radical_eq_sInf,
    Ideal.mem_sInf]
  rintro J ⟨_,_⟩
  exact J.ker_algebraMap_residueField ▸ RingHom.mem_ker.mpr (h _)

omit [IsLocalRing R] in
/-- Make a point in the local ring with prescribed values in all fields,
using a coordinate vector that is nonzero at the closed point. -/
lemma realize_proj (r : R →+* K) [IsLocalHom r] (v : Fin 3 → R)
    (hv : Unimod (r ∘ v))
    (F : ∀ {L : Type} [Field L] (i : R →+* L), (E.map i).toProjective.Point)
    (hF : ∀ {L : Type} [Field L] (i : R →+* L),
      i ∘ v ≠ 0 → ∃ Z : (E.map i).Pt, Z.Rep (i ∘ v) ∧ Z.proj = F i) :
    ∃ Z : E.Pt, ∀ {L : Type} [Field L] (i : R →+* L), (Z.map i).proj = F i := by
  obtain ⟨j,hj⟩ := hv.exists_isUnit
  have u := (isUnit_map_iff r (v j)).mp hj
  have hn {L : Type} [Field L] (i : R →+* L) : i ∘ v ≠ 0 :=
    fun he => (u.map i).ne_zero (congrFun he j)

  have h : E.eqn v = 0 := zero_of_field _ (by
    intro L _ i
    obtain ⟨_,hz,_⟩ := hF i (hn i)
    rw [← eqn_map]
    exact hz.eqn)
  refine ⟨E.mkPt v (unimod_of_isUnit u) h, fun i => ?_⟩
  obtain ⟨Z,hz,e⟩ := hF i (hn i)
  exact (congrArg proj (((rep_mkPt ..).map i).unique hz)).trans e

lemma realize_neg (r : R →+* K) [IsLocalHom r] (P : E.Pt) :
    ∃ Z : E.Pt, ∀ {L : Type} [Field L] (i : R →+* L),
      (Z.map i).proj = -(P.map i).proj := by
  obtain ⟨v,hv⟩ := P.exists_rep
  let w := E.toProjective.neg v
  have rad {L : Type} [Field L] (i : R →+* L) :
      ∃ Z : (E.map i).Pt, Z.Rep (i ∘ w) ∧ Z.proj = -(P.map i).proj := by
    obtain ⟨Z,hZ⟩ := proj_surjective (-(P.map i).proj)
    exact ⟨Z,(E.toProjective.map_neg i v) ▸ (hv.map i).neg_proj hZ,hZ⟩
  exact realize_proj r w (rad r).choose_spec.1.plane.unimod _ (fun i _ => rad i)


lemma realize_add_ne (r : R →+* K) [IsLocalHom r] (P Q : E.Pt)
    (hne : (P.map r).proj ≠ (Q.map r).proj) :
    ∃ Z : E.Pt, ∀ {L : Type} [Field L] (i : R →+* L),
      (Z.map i).proj = (P.map i).proj + (Q.map i).proj := by
  obtain ⟨v,hv⟩ := P.exists_rep
  obtain ⟨w,hw⟩ := Q.exists_rep
  let t := E.toProjective.addXYZ v w
  have rad {L : Type} [Field L] (i : R →+* L)
      (hi : (P.map i).proj ≠ (Q.map i).proj) :
      ∃ Z : (E.map i).Pt, Z.Rep (i ∘ t) ∧
        Z.proj = (P.map i).proj + (Q.map i).proj := by
    obtain ⟨Z,hZ⟩ := proj_surjective ((P.map i).proj + (Q.map i).proj)
    exact ⟨Z,(E.toProjective.map_addXYZ i v w) ▸ (hv.map i).add_of_ne (hw.map i) hZ hi,hZ⟩
  refine realize_proj r t (rad r hne).choose_spec.1.plane.unimod _ (fun i hn => rad i (fun e => hn ?_))
  exact (E.toProjective.map_addXYZ i v w).symm.trans
    (addXYZ_vanish (E.map i) (((hw.map i).eq_iff (hv.map i)).mp (proj_injective e.symm)))

end Local


section Local

def Good {E : EC K} (P Q T : E.Pt) : Prop :=
  P.proj = -Q.proj → P.proj ≠ T.proj ∧ P.proj ≠ -T.proj ∧ T.proj ≠ -T.proj

lemma Good.cast {E E' : EC K} (h : E = E') (P Q T : E.Pt) :
    Good (P.cast h) (Q.cast h) (T.cast h) ↔ Good P Q T := by cases h; rfl

lemma realize_sub [IsLocalRing R] [_root_.IsReduced R] {E : EC R}
    (r : R →+* K) [IsLocalHom r] (P Q T : E.Pt)
    (h : Good (P.map r) (Q.map r) (T.map r)) :
    ∃ Z : E.Pt, ∀ {L : Type} [Field L] (i : R →+* L),
      (Z.map i).proj = (P.map i).proj - (Q.map i).proj := by
  obtain ⟨N,hN⟩ := realize_neg r Q
  simp_rw [sub_eq_add_neg, ← hN]
  by_cases he : (P.map r).proj = (N.map r).proj
  swap
  · exact realize_add_ne r P N he
  obtain ⟨hnt,hnm,hne⟩ := h (he.trans (hN r))
  obtain ⟨A,hA⟩ := realize_neg r T
  obtain ⟨B,hB⟩ := realize_add_ne r P T hnt
  obtain ⟨C,hC⟩ := realize_add_ne r N A (by rwa [← he,hA])

  obtain ⟨Z,hZ⟩ := realize_add_ne r B C (by
    rw [hB, hC, hA, he]
    exact fun e => hne (add_left_cancel e))
  refine ⟨Z, fun i => ?_⟩
  rw [hZ,hB,hC,hA]
  abel

end Local

def fieldSub {E : EC K} (P Q : E.Pt) : E.Pt :=
  (proj_surjective (P.proj-Q.proj)).choose

lemma proj_fieldSub {E : EC K} (P Q : E.Pt) :
    (fieldSub P Q).proj = P.proj-Q.proj :=
  (proj_surjective _).choose_spec

end Pt

namespace Universal

open SFT

theorem exists_sub :
    let E := family
    ∃ f : E.scheme.prod E.scheme ⟶ E.scheme,
      ∀ {K : Type} [Field K] [IsAlgClosed K] (i : A →+* K)
          (x y : E.scheme.pt (Sp.pt i)),
        E.points i (f.pt (pairPt x y)) =
          Pt.fieldSub (E.points i x) (E.points i y) := by
  intro E
  let X := E.scheme.prod E.scheme
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have := Smooth.isReduced X.π
  obtain ⟨f,hf⟩ := exists_hom_of_sp_lifts (X := X) (Y := E.scheme)
    (fun i x => (E.points i).symm
      (Pt.fieldSub (E.points i ((fst _ _).pt x)) (E.points i ((snd _ _).pt x))))
    (fst X E.scheme)
    (fun i z => Pt.Good (E.points i ((fst _ _).pt ((fst _ _).pt z)))
      (E.points i ((snd _ _).pt ((fst _ _).pt z))) (E.points i ((snd _ _).pt z))) (by
      intro K _ _ i x
      obtain ⟨T,hT⟩ := Pt.exists_aux (E.points i ((fst _ _).pt x))
      refine ⟨pairPt x ((E.points i).symm T), ?_, fst_pairPt ..⟩
      rw [fst_pairPt,snd_pairPt, Equiv.apply_symm_apply]
      exact fun _ => hT)
    (by
      intro B K _ _ _ _ _ i z r _ h
      simp only [Hom.pt_bmap, points_bmap] at h
      obtain ⟨Q,hQ⟩ := Pt.realize_sub r _ _ _ h
      refine ⟨(E.points i).symm Q, fun j => ?_⟩
      rw [bmap_points_symm]
      simp only [Hom.pt_bmap,points_bmap]
      congr 1
      exact Pt.proj_injective ((hQ _).trans (Pt.proj_fieldSub ..).symm))
  exact ⟨f, fun i x y => by rw [hf,fst_pairPt,snd_pairPt,Equiv.apply_symm_apply]⟩


def op (i : A →+* R) (P Q : (family.map i).Pt) : (family.map i).Pt :=
  family.points i (exists_sub.choose.pt (pairPt ((family.points i).symm P)
    ((family.points i).symm Q)))

lemma op_map (i : A →+* R) (P Q : (family.map i).Pt) (f : R →+* S) :
    (op i P Q).map f = op (f.comp i) (P.map f) (Q.map f) := by
  unfold op
  rw [← points_bmap, ← Hom.pt_bmap, bmap_pairPt, bmap_points_symm,bmap_points_symm]

lemma op_proj [IsAlgClosed K] (i : A →+* K) (P Q : (family.map i).Pt) :
    (op i P Q).proj = P.proj - Q.proj := by
  rw [op,exists_sub.choose_spec,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Pt.proj_fieldSub]

theorem hit (E : EC R) : ∃ i, family.map i = E :=
  ⟨specialize E,map_specialize E⟩

end Universal

open Universal

namespace Pt

instance {E : EC R} : Sub E.Pt :=
  ⟨fun P Q => (op (specialize E) (P.cast (map_specialize E).symm)
    (Q.cast (map_specialize E).symm)).cast (map_specialize E)⟩


instance {E : EC R} : Neg E.Pt := ⟨fun P => 0 - P⟩
instance {E : EC R} : Add E.Pt := ⟨fun P Q => P - -Q⟩

lemma sub_op' {E : EC R} (i : A →+* R) (e : family.map i = E) (P Q : E.Pt) :
    P - Q = (op i (P.cast e.symm) (Q.cast e.symm)).cast e := by
  have : i = specialize E := inj (e.trans (map_specialize E).symm)
  subst i; rfl

lemma sub_op (i : A →+* R) (P Q : (family.map i).Pt) :
    P - Q = op i P Q := sub_op' i rfl ..

@[simp] lemma map_sub {E : EC R} (P Q : E.Pt) (f : R →+* S) :
    (P - Q).map f = P.map f - Q.map f := by
  obtain ⟨i,rfl⟩ := hit E
  rw [sub_op,op_map]
  exact (sub_op ..).symm

@[simp] lemma map_neg {E : EC R} (P : E.Pt) (f : R →+* S) :
    (-P).map f = -(P.map f) := by
  change (0-P).map _ = _
  rw [map_sub,map_zero]
  rfl

@[simp] lemma map_add {E : EC R} (P Q : E.Pt) (f : R →+* S) :
    (P + Q).map f = P.map f + Q.map f := by
  change (P - -Q).map _ = _
  rw [map_sub,map_neg]
  rfl


private lemma proj_sub_ac [IsAlgClosed K] {E : EC K} (P Q : E.Pt) :
    (P - Q).proj = P.proj - Q.proj := by
  obtain ⟨i,rfl⟩ := hit E
  rw [sub_op,op_proj]

lemma fieldSub_map {E : EC K} (P Q : E.Pt) (f : K →+* L) :
    (fieldSub P Q).map f = fieldSub (P.map f) (Q.map f) := by
  obtain ⟨v,hv⟩ := P.exists_rep
  obtain ⟨w,hw⟩ := Q.exists_rep
  obtain ⟨N,hn⟩ := proj_surjective (-Q.proj)
  have hm : (N.map f).proj = -(Q.map f).proj := by
    apply Point.ext
    rw [((hw.neg_proj hn).map f).proj,Point.neg_point,(hw.map f).proj,negMap_eq]
    exact congrArg _ (E.toProjective.map_neg ..).symm
  obtain ⟨t,ht⟩ := N.exists_rep
  exact ((hv.add_proj ht ((proj_fieldSub ..).trans (by rw [hn,sub_eq_add_neg]))).map f).unique
    ((E.toProjective.map_add f hv.nonsingular ht.nonsingular) ▸
      ((hv.map f).add_proj (ht.map f) ((proj_fieldSub ..).trans (by rw [hm,sub_eq_add_neg]))))


@[simp] theorem proj_sub {E : EC K} (P Q : E.Pt) :
    (P - Q).proj = P.proj - Q.proj := by
  have : P - Q = fieldSub P Q := by
    let i := algebraMap K (AlgebraicClosure K)
    apply map_injective i.injective
    beta_reduce
    rw [map_sub,fieldSub_map]
    exact proj_injective ((proj_sub_ac ..).trans (proj_fieldSub ..).symm)
  rw [this,proj_fieldSub]

@[simp] theorem proj_neg {E : EC K} (P : E.Pt) :
    (-P).proj = -P.proj := by
  change (0-P).proj = _
  rw [proj_sub, proj_zero,zero_sub]

@[simp] theorem proj_add {E : EC K} (P Q : E.Pt) :
    (P+Q).proj = P.proj + Q.proj := by
  change (P - -Q).proj = _
  rw [proj_sub,proj_neg,sub_neg_eq_add]

end Pt

open SFT

theorem identity_three
    (F G : ∀ {B : Type} [CommRing B] (E : EC B), E.Pt → E.Pt → E.Pt → E.Pt)
    (hf : ∀ {R S : Type} [CommRing R] [CommRing S] (E : EC R) (P Q T : E.Pt) (i : R →+* S),
      (F E P Q T).map i = F _ (P.map i) (Q.map i) (T.map i))
    (hg : ∀ {R S : Type} [CommRing R] [CommRing S] (E : EC R) (P Q T : E.Pt) (i : R →+* S),
      (G E P Q T).map i = G _ (P.map i) (Q.map i) (T.map i))

    (e : ∀ {K : Type} [Field K] [IsAlgClosed K] (E : EC K) (P Q T : E.Pt),
      (F E P Q T).proj = (G E P Q T).proj)
    (E : EC R) (P Q T : E.Pt) : F E P Q T = G E P Q T := by
  let Y := family.scheme
  let X := Y.prod (Y.prod Y)
  have := Smooth.isReduced X.π
  let a : X ⟶ Y := fst _ _
  let b : X ⟶ Y := snd _ _ ≫ fst _ _
  let c : X ⟶ Y := snd _ _ ≫ snd _ _
  obtain ⟨f,hf'⟩ := exists_hom_of_bmap (X := X) (Y := Y)
    (fun i x => (family.points i).symm
      (F _ (family.points _ (a.pt x)) (family.points _ (b.pt x)) (family.points _ (c.pt x))))
    (by intros; simp only [Hom.pt_bmap, bmap_points_symm, points_bmap,hf]; rfl)
  obtain ⟨g,hg'⟩ := exists_hom_of_bmap (X := X) (Y := Y)
    (fun i x => (family.points i).symm
      (G _ (family.points _ (a.pt x)) (family.points _ (b.pt x)) (family.points _ (c.pt x))))
    (by intros; simp only [Hom.pt_bmap, bmap_points_symm, points_bmap,hg]; rfl)
  obtain rfl : f = g := Hom.ext_spAC (fun i x => by rw [hf',hg', Pt.proj_injective (e ..)])

  obtain ⟨i,rfl⟩ := hit E
  let x : X.pt (Sp.pt i) := pairPt ((family.points i).symm P)
    (pairPt ((family.points i).symm Q) ((family.points i).symm T))
  simpa [a,b,c,x] using ((family.points i).symm.injective ((hf' i x).symm.trans (hg' i x)))


instance {E : EC R} : AddCommGroup E.Pt where
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc P Q T := identity_three
    (fun _ x y z => x+y+z) (fun _ x y z => x+(y+z))
    (by simp) (by simp) (by simp [add_assoc]) E P Q T
  zero_add P := identity_three
    (fun _ x _ _ => 0+x) (fun _ x _ _ => x)
    (by simp) (by simp) (by simp) E P P P
  add_zero P := identity_three
    (fun _ x _ _ => x+0) (fun _ x _ _ => x)
    (by simp) (by simp) (by simp) E P P P
  neg_add_cancel P := identity_three
    (fun _ x _ _ => -x+x) (fun _ _ _ _ => 0)
    (by simp) (by simp) (by simp) E P P P
  sub_eq_add_neg P Q := identity_three
    (fun _ x y _ => x-y) (fun _ x y _ => x + -y)
    (by simp) (by simp) (fun _ _ _ _ => by simp; exact sub_eq_add_neg ..) E P Q P
  add_comm P Q := identity_three
    (fun _ x y _ => x+y) (fun _ x y _ => y+x)
    (by simp) (by simp) (fun _ _ _ _ => by simp; exact add_comm ..) E P Q P


def mapPt (E : EC R) (f : R →+* S) : E.Pt →+ (E.map f).Pt where
  toFun P := P.map f
  map_add' _ _ := Pt.map_add ..
  map_zero' := Pt.map_zero _

@[simp] lemma mapPt_apply (E : EC R) (f : R →+* S) (P) : E.mapPt f P = P.map f := rfl

def projEquiv (E : EC K) : E.Pt ≃+ E.toProjective.Point :=
  { Equiv.ofBijective Pt.proj ⟨Pt.proj_injective, Pt.proj_surjective⟩ with
    map_add' := Pt.proj_add }

def affineEquiv (E : EC K) [DecidableEq K] : E.Pt ≃+ E.toAffine.Point :=
  E.projEquiv.trans (Point.toAffineAddEquiv _)

lemma affineEquiv_aff (E : EC K) [DecidableEq K] (x y) (h) :
    E.affineEquiv (E.aff x y h) =
      .some x y (Affine.equation_iff_nonsingular.mp h) := by
  let e := Point.toAffineAddEquiv E.toProjective
  apply e.symm.injective
  change e.symm (e (E.aff x y h).proj) = _
  rw [AddEquiv.symm_apply_apply]
  exact Point.ext (E.rep_aff ..).proj

namespace Pt

variable {E : EC R}

@[simp] lemma map_nsmul (n : ℕ) (P : E.Pt) (f : R →+* S) :
    (n • P).map f = n • P.map f := _root_.map_nsmul (E.mapPt f) n P

@[simp] lemma map_zsmul (n : ℤ) (P : E.Pt) (f : R →+* S) :
    (n • P).map f = n • P.map f := _root_.map_zsmul (E.mapPt f) n P


section

variable {F : EC S} (f : R →+* S) (h : E.map f = F)

@[simp] lemma mapTo_zero : (0 : E.Pt).mapTo f h = 0 := by subst F; exact Pt.map_zero _

@[simp] lemma mapTo_add (P Q : E.Pt) :
    (P+Q).mapTo f h = P.mapTo f h + Q.mapTo f h := by subst F; exact Pt.map_add ..

@[simp] lemma mapTo_neg (P : E.Pt) :
    (-P).mapTo f h = -P.mapTo f h := by subst F; exact Pt.map_neg ..

@[simp] lemma mapTo_sub (P Q : E.Pt) :
    (P-Q).mapTo f h = P.mapTo f h - Q.mapTo f h := by subst F; exact Pt.map_sub ..

@[simp] lemma mapTo_nsmul (n : ℕ) (P : E.Pt) :
    (n • P).mapTo f h = n • P.mapTo f h := by subst F; exact Pt.map_nsmul ..

@[simp] lemma mapTo_zsmul (n : ℤ) (P : E.Pt) :
    (n • P).mapTo f h = n • P.mapTo f h := by subst F; exact Pt.map_zsmul ..

end

end Pt

def mapToPt (E : EC R) (f : R →+* S) {F} (h : E.map f = F) : E.Pt →+ F.Pt where
  toFun P := P.mapTo f h
  map_add' := Pt.mapTo_add f h
  map_zero' := Pt.mapTo_zero ..

@[simp] lemma mapToPt_apply (E : EC R) (f : R →+* S) {F} (h : E.map f = F) (P) :
    E.mapToPt f h P = P.mapTo f h := rfl

end OAI.NumberTheory.Transcendence.Modularity.EC
