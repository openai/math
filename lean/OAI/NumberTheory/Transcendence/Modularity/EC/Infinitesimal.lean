module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected

import Mathlib.Algebra.TrivSqZeroExt.Ideal

public import OAI.NumberTheory.Transcendence.Modularity.EC.Charts
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
Infinitesimal points. Relative dimension and geometric integrality.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory DualNumber

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S : Type} [CommRing R] [CommRing S] (E : EC R)

open PSpace WeierstrassCurve.Projective in
/-- The infinitesimal point of parameter `x` at the origin, in the coordinate X/Y. -/
def infinitesimal (x : R) (h : x^2 = 0) : E.Pt :=
  E.mkPt ![x,1,0] (unimod_of_isUnit (i := 1) isUnit_one)
    ((equation_of_Z_eq_zero rfl).mpr (by change x^3 = 0; rw [pow_succ,h,zero_mul]))

lemma rep_infinitesimal (x h) : (E.infinitesimal x h).Rep ![x,1,0] := Pt.rep_mkPt ..

@[simp] lemma t_infinitesimal (x h) : (E.infinitesimal x h).t = x :=
  (Pt.rep_y.mp (E.rep_infinitesimal ..)).2.1

@[simp] lemma infinitesimal_zero (h) : E.infinitesimal 0 h = 0 :=
  (E.rep_infinitesimal ..).unique Pt.rep_zero

lemma infinitesimal_eq_zero (x h) : E.infinitesimal x h = 0 ↔ x = 0 :=
  ⟨fun e => by rw [← E.t_infinitesimal x h, e, Pt.t_zero], by rintro rfl; simp⟩

open WeierstrassCurve.Projective in
lemma infinitesimal_map (x h) (i : R →+* S) :
    (E.infinitesimal x h).map i =
      (E.map i).infinitesimal (i x) (by rw [← map_pow,h,map_zero]) :=
  ((E.rep_infinitesimal ..).map i).unique
    (by rw [comp_fin3,map_one,map_zero]; exact rep_infinitesimal ..)

lemma infinitesimal_mapTo (x h) (i : R →+* S) {F} (hE : E.map i = F) :
    (E.infinitesimal x h).mapTo i hE =
      F.infinitesimal (i x) (by rw [← map_pow,h,map_zero]) := by
  subst F
  exact E.infinitesimal_map ..


open PrimeSpectrum in
lemma Pt.exists_infinitesimal {E : EC R} (P : E.Pt)
    (i : R →+* S) (hi : Function.Surjective i) (h2 : RingHom.ker i ^ 2 = 0)
    (h : P.map i = 0) :
    ∃ x : R, ∃ hx : x^2 = 0, P = E.infinitesimal x hx ∧ i x = 0 := by
  have hs : Function.Surjective (comap i) := by
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hi, ← zeroLocus_pow _ two_ne_zero,
      h2]; simp
  have := IsLocalHom.of_comap_surjective i hs
  have hP : P.AtY := by
    have e : (P.map i).AtY := h ▸ Pt.atY_zero
    intro x _
    obtain ⟨y,rfl⟩ := hs x
    exact @e y trivial
  have ht : i P.t = 0 := by rw [← hP.t_map,h,Pt.t_zero]
  have hsq : P.t ^ 2 = 0 :=
    show P.t ^ 2 ∈ (0 : Ideal R) from h2 ▸ Ideal.pow_mem_pow (RingHom.mem_ker.mpr ht) 2
  have hu := isUnit_of_map_unit i P.u (by rw [← hP.u_map,h,Pt.u_zero]; exact isUnit_one)
  have hz : P.z = 0 := hu.mul_right_cancel (by rw [← hP.t_cube,pow_succ,hsq,zero_mul,zero_mul])
  exact ⟨P.t,hsq,(E.rep_infinitesimal ..).unique ((hz ▸ hP.rep) : P.Rep _) |>.symm,ht⟩


open TrivSqZeroExt in
lemma infinitesimal_add (x y : R) (hx : x^2 = 0) (hy : y^2 = 0) (hxy : x*y = 0) :
    E.infinitesimal x hx + E.infinitesimal y hy =
      E.infinitesimal (x+y) (by rw [add_sq,hx,hy,mul_assoc,hxy]; simp) := by
  let A := TrivSqZeroExt R (R × R)
  let F := E.map (algebraMap R A)
  let p := (fstHom R R (R × R)).toRingHom
  let pt (z : R × R) := F.infinitesimal (inr z) (by rw [sq,inr_mul_inr])
  have hzero (z) : (pt z).map p = 0 := by
    rw [infinitesimal_map, infinitesimal_eq_zero]
    rfl
  obtain ⟨w,hw,hww,hw0⟩ := (pt (1,0) + pt (0,1)).exists_infinitesimal p
    (fun z => ⟨inl z,rfl⟩) (kerIdeal_sq ..) (by rw [Pt.map_add,hzero,hzero,add_zero])
  have e : w = inr (1,1) := by
    have h1 := congrArg (fun P => (P.map (TrivSqZeroExt.map (LinearMap.fst R R R)).toRingHom).t) hww
    have h2 := congrArg (fun P => (P.map (TrivSqZeroExt.map (LinearMap.snd R R R)).toRingHom).t) hww
    simp [A,map_inr,pt,Pt.map_add,infinitesimal_map] at h1 h2
    exact TrivSqZeroExt.ext hw0 (Prod.ext (by simpa using congrArg snd h1.symm)
      (by simpa using congrArg snd h2.symm))
  subst w
  let l : R × R →ₗ[R] R := x • LinearMap.fst .. + y • LinearMap.snd ..
  have hl (u v) : l u * l v = 0 := by
    simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.fst_apply,
      LinearMap.snd_apply]
    linear_combination u.1*v.1*hx + (u.1*v.2+u.2*v.1)*hxy + u.2*v.2*hy
  let g := liftEquivOfComm ⟨l,hl⟩
  have hc : F.map g.toRingHom = E := by
    change E.map (g.toRingHom.comp (algebraMap R A)) = E
    rw [show g.toRingHom.comp (algebraMap R A) = RingHom.id R from RingHom.ext (fun x => (g.commutes x)),map_id]
  have := congrArg (fun P => P.mapTo g.toRingHom hc) hww
  simpa [A,g,pt,Pt.mapTo_add,infinitesimal_mapTo,liftEquivOfComm_apply,lift_apply_inr,l] using this

open TrivSqZeroExt

def dot (x : R) : (E.map (algebraMap R R[ε])).Pt :=
  infinitesimal _ (inr x) (by rw [sq,inr_mul_inr])

@[simp] lemma dot_t (x : R) : (E.dot x).t = inr x := t_infinitesimal ..

lemma dot_injective : Function.Injective E.dot :=
  fun _ _ h => by simpa using congrArg (fun P => snd P.t) h

@[simp] lemma dot_zero : E.dot 0 = 0 := by simp [dot]
lemma dot_add (x y : R) : E.dot (x+y) = E.dot x + E.dot y := by
  rw [dot,dot,dot,infinitesimal_add _ _ _ _ _ (inr_mul_inr ..)]
  simp [add_smul]

@[simp] lemma red_dot (x : R) : (E.dot x).map (red R) = 0 := by
  rw [dot,infinitesimal_map,infinitesimal_eq_zero]
  rfl

lemma exists_dot {P : (E.map (algebraMap R R[ε])).Pt} (h : P.map (red R) = 0) :
    ∃ x, P = E.dot x := by
  obtain ⟨w,_,rfl,hw⟩ := P.exists_infinitesimal _ red_surjective (kerIdeal_sq ..) h
  obtain ⟨x,rfl⟩ : ∃ x, w = inr x := ⟨snd w,TrivSqZeroExt.ext hw rfl⟩
  exact ⟨x,rfl⟩

namespace Hom

variable {E} {F : EC R} (f : E.Hom F)

def tangent : R :=
  snd (f.act _ (E.dot 1)).t

lemma tangent_dot : f.act _ (E.dot 1) = F.dot f.tangent := by
  obtain ⟨x,h⟩ := F.exists_dot (P := f.act _ (E.dot 1)) (by rw [← act_map,red_dot]; exact _root_.map_zero (f.act _))
  simp [tangent,h]

lemma act_infinitesimal (i : R →+* S) (x hx) :
    f.act i ((E.map i).infinitesimal x hx) =
      (F.map i).infinitesimal (i f.tangent * x) (by rw [mul_pow,hx,mul_zero]) := by
  obtain ⟨j,rfl,hj⟩ : ∃ j : R[ε] →+* S, i = j.comp (algebraMap R R[ε]) ∧ j ε = x := by
    let := i.toAlgebra
    let j := DualNumber.lift ⟨(Algebra.ofId R S,x), (sq x).symm.trans hx, fun _ => Commute.all ..⟩
    exact ⟨j.toRingHom,(RingHom.ext (fun z => j.commutes z)).symm, lift_apply_eps _⟩
  have h := congrArg (fun P => P.map j) f.tangent_dot
  have eq : j (inr f.tangent) = j (algebraMap R _ f.tangent) * x := by
    rw [← hj, ← _root_.map_mul]; congr 1; ext <;> simp
  rw [← act_map,dot,dot,infinitesimal_map,infinitesimal_map] at h
  simpa only [show j (inr 1) = x from hj, eq] using! h

lemma infinitesimal (x hx) :
    f.pt (E.infinitesimal x hx) =
      F.infinitesimal (f.tangent * x) (by rw [mul_pow,hx,mul_zero]) :=
  act_infinitesimal f (RingHom.id _) ..


lemma act_dot (x : R) : f.act _ (E.dot x) = F.dot (f.tangent * x) := by
  rw [dot, act_infinitesimal,dot]
  congr 1; ext <;> simp [mul_comm]

@[simp] lemma tangent_map (i : R →+* S) : (f.map i).tangent = i f.tangent := by
  rw [tangent,map_act,dot]
  change snd (f.act _ ((E.map ((algebraMap S S[ε]).comp i)).infinitesimal _ _)).t = _
  rw [act_infinitesimal,t_infinitesimal]
  simp

@[simp] lemma tangent_mapTo (i : R →+* S) {E' F'} (hE : E.map i = E') (hF : F.map i = F') :
    (f.mapTo i hE hF).tangent = i f.tangent := by
  subst E' F'
  exact tangent_map ..

@[simp] lemma tangent_zero : (0 : E.Hom F).tangent = 0 := by simp [tangent]
@[simp] lemma tangent_one : (1 : E.End).tangent = 1 := by simp [tangent]

@[simp] lemma tangent_add (g : E.Hom F) :
    (f + g).tangent = f.tangent + g.tangent :=
  F.dot_injective (by rw [← tangent_dot,add_act,tangent_dot,tangent_dot,dot_add])

@[simp] lemma tangent_comp {G : EC R} (g : F.Hom G) (f : E.Hom F) :
    (g.comp f).tangent = g.tangent * f.tangent :=
  G.dot_injective (by rw [← tangent_dot,comp_act,tangent_dot,act_dot])

def tangentAdd : E.Hom F →+ R where
  toFun := tangent
  map_zero' := tangent_zero
  map_add' := tangent_add

def tangentRing : E.End →+* R where
  __ := tangentAdd
  map_one' := tangent_one
  map_mul' := tangent_comp


@[simp] lemma tangentAdd_apply : tangentAdd f = f.tangent := rfl
@[simp] lemma tangentRing_apply (f : E.End) : tangentRing f = f.tangent := rfl

@[simp] lemma tangent_neg : (-f).tangent = -f.tangent :=
  _root_.map_neg tangentAdd f
@[simp] lemma tangent_sub (g : E.Hom F) : (f-g).tangent = f.tangent - g.tangent :=
  _root_.map_sub tangentAdd f g
@[simp] lemma tangent_nsmul (n : ℕ) : (n • f).tangent = n • f.tangent :=
  _root_.map_nsmul tangentAdd n f
@[simp] lemma tangent_zsmul (n : ℤ) : (n • f).tangent = n • f.tangent :=
  _root_.map_zsmul tangentAdd n f

@[simp] lemma tangent_mul (f g : E.End) : (f*g).tangent = f.tangent * g.tangent :=
  tangent_comp ..
@[simp] lemma tangent_pow (f : E.End) (n : ℕ) : (f^n).tangent = f.tangent ^ n :=
  _root_.map_pow tangentRing f _
@[simp] lemma tangent_natCast (n : ℕ) : (n : E.End).tangent = n :=
  _root_.map_natCast tangentRing n
@[simp] lemma tangent_intCast (n : ℤ) : (n : E.End).tangent = n :=
  _root_.map_intCast tangentRing n
@[simp] lemma tangent_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : E.End).tangent = n :=
  tangent_natCast n

end Hom

open Scheme.Hom

variable (i : R →+* S) (P : (E.map i).Pt)

def dualLift (z : S) : E.scheme.X.pt S[ε] :=
  E.lift ((algebraMap S S[ε]).comp i)
    (P.map (algebraMap S S[ε]) + (E.map i).dot z)

lemma dualLift_injective : Function.Injective (E.dualLift i P) :=
  fun _ _ h => (E.map i).dot_injective (add_left_cancel (E.lift_injective _ h))

lemma dualLift_zero :
    E.dualLift i P 0 = (E.lift i P).map (algebraMap S S[ε]) := by
  rw [dualLift,map_lift,dot_zero,add_zero]

lemma red_dualLift (z) : (E.dualLift i P z).map (red S) = E.lift i P := by
  erw [dualLift,map_lift,Pt.map_add,Pt.map_map,red_dot]
  exact congrArg (E.lift i) ((add_zero _).trans P.map_id)

lemma dualLift_scale (l : S →ₗ[S] S) (z) :
    (E.dualLift i P z).map (TrivSqZeroExt.map l).toRingHom =
      E.dualLift i P (l z) := by
  let j := (TrivSqZeroExt.map l).toRingHom
  have e : j.comp (algebraMap S S[ε]) = algebraMap S S[ε] :=
    RingHom.ext fun _ => (TrivSqZeroExt.map l).commutes _
  erw [dualLift,dualLift,map_lift,Pt.map_add,Pt.map_map,dot,dot,infinitesimal_map]

  change E.lift ((j.comp (algebraMap S S[ε])).comp i)
    (P.map _ + ((E.map i).map (j.comp (algebraMap S S[ε]))).infinitesimal (j (inr z)) _) = _
  simp only [show j (inr z) = inr (l z) from map_inr ..]
  erw [e]
  rfl

variable [IsLocalRing S]

lemma tangent_equiv_exists :
    ∃ g : S ≃ₗ[S] E.scheme.π.Tangent (E.lift i P),
      ∀ z, (g z).dualPt = E.dualLift i P z := by
  obtain ⟨u,hu⟩ := Tangent.exists_dualPt (f := E.scheme.π) _ (E.red_dualLift i P 1)
    (by
      rw [E.π_lift i P, Sp.pt_map]
      exact E.π_lift ((algebraMap S S[ε]).comp i)
        (P.map (algebraMap S S[ε]) + (E.map i).dot 1))
  let f := LinearMap.toSpanSingleton S _ u
  have eq (z : S) : (f z).dualPt = E.dualLift i P z := by
    let l := z • (LinearMap.id : S →ₗ[S] S)
    rw [← show l 1 = z by simp [l]]
    rw [← dualLift_scale,← hu,Tangent.dualPt,Tangent.dualPt,Scheme.pt.map_map]
    congr 1
    ext <;> simp [f,l]
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y h => E.dualLift_injective i P
    (by rw [← eq,← eq,h]), fun v => ?_⟩, eq⟩
  obtain ⟨Q,hQ⟩ := E.lift_surj ((algebraMap S S[ε]).comp i) v.dualPt
    (by simp [v.pt_dualPt])

  have hv := v.map_red_dualPt
  rw [← hQ,map_lift] at hv
  have hp := E.lift_injective i hv
  change ((E.map i).map (algebraMap S S[ε])).Pt at Q
  obtain ⟨z,hz⟩ := (E.map i).exists_dot (P := Q - P.map (algebraMap S S[ε])) (by
    rw [Pt.map_sub, Pt.map_map]
    exact sub_eq_zero.mpr (hp.trans P.map_id.symm))
  exact ⟨z,Tangent.dualPt_injective (by rw [eq,dualLift,← hz,add_sub_cancel, hQ])⟩

def tangentEquiv : S ≃ₗ[S] E.scheme.π.Tangent (E.lift i P) :=
  (E.tangent_equiv_exists i P).choose

lemma dualPt_tangentEquiv (z) :
    (E.tangentEquiv i P z).dualPt = E.dualLift i P z :=
  (E.tangent_equiv_exists i P).choose_spec z


lemma rdim (x : E.scheme.X) : E.scheme.π.rdim x = 1 := by
  obtain ⟨i,P,h⟩ := E.exists_lift (E.scheme.X.ptOs x)
  rw [← Scheme.pt.support_ptOs x, ← h,
    ← (E.scheme.π.smoothAt _).finrank_tangent, ← (E.tangentEquiv i P).finrank_eq,
    Module.finrank_self]

instance : SmoothOfRelativeDimension 1 E.scheme.π :=
  smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance,E.rdim⟩


instance : GeometricallyIntegral E.scheme.π := by
  constructor
  intro K _ y Z fst snd sq
  obtain ⟨i,rfl⟩ := Spec.map_surjective y
  exact IsIntegral.of_isIso
    ((E.pullback i.hom).isoPullback ≪≫ sq.isoPullback.symm).hom

instance : GeometricallyConnected E.scheme.π := by
  constructor
  intro K _ y Z fst snd sq
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y fst snd sq
  infer_instance

instance [ConnectedSpace (Sp R)] : ConnectedSpace E.scheme.X :=
  GeometricallyConnected.connectedSpace E.scheme.π E.scheme.π.isOpenMap

namespace Hom
variable {E} {F : EC R}

omit [IsLocalRing S] in
lemma dualLift_act (f : E.Hom F) (z : S) :
    f.mor.hom.pt (E.dualLift i P z) =
      F.dualLift i (f.act i P) (i f.tangent * z) := by
  erw [dualLift, ← lift_act, dualLift, _root_.map_add, act_map]
  apply congrArg (F.lift _)
  apply congrArg (fun x => (f.act i P).map (algebraMap S S[ε]) + x)
  exact (f.map_act i (algebraMap S _) _).symm.trans <|
    ((f.map i).act_dot z).trans (by rw [tangent_map])


lemma relD_tangentEquiv (f : E.Hom F) (z : S) :
    f.mor.hom.relD f.mor.over (f.lift_act i P).symm (E.tangentEquiv i P z) =
      F.tangentEquiv i _ (i f.tangent * z) :=
  Tangent.dualPt_injective (by
    rw [relD_dualPt, dualPt_tangentEquiv, dualPt_tangentEquiv, dualLift_act])

lemma etaleAt_iff (f : E.Hom F) :
    f.mor.hom.EtaleAt (E.lift i P).support ↔ IsUnit (i f.tangent) := by
  rw [etaleAt_iff_bijective_relD f.mor.over (f.lift_act i P).symm
    (E.scheme.π.smoothAt _) (F.scheme.π.smoothAt _)]
  rw [← (E.tangentEquiv i P).bijective.of_comp_iff]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.surjective (F.tangentEquiv i _ 1)
    rw [Function.comp_apply,relD_tangentEquiv] at hx
    exact IsUnit.of_mul_eq_one _ ((F.tangentEquiv i _).injective hx)
  · intro h
    have hb := (F.tangentEquiv i (f.act i P)).bijective.comp h.unit.mulLeft.bijective
    exact (show (_ ∘ _) = _ from funext (relD_tangentEquiv i P f)) ▸ hb


lemma etale_iff (f : E.Hom F) : Etale f.mor.hom ↔ IsUnit f.tangent := by
  rw [etale_iff_forall_etaleAt]
  constructor
  · intro h
    by_contra hn
    obtain ⟨I,_,hI⟩ := exists_max_ideal_of_mem_nonunits hn
    let := Ideal.Quotient.field I
    exact ((f.etaleAt_iff (Ideal.Quotient.mk I) 0).mp (h _)).ne_zero
      (Ideal.Quotient.eq_zero_iff_mem.mpr hI)
  · intro h x
    obtain ⟨i,P,hP⟩ := E.exists_lift (E.scheme.X.ptOs x)
    rw [← Scheme.pt.support_ptOs x, ← hP]
    exact (etaleAt_iff ..).mpr (h.map i)

lemma etale_natCast (n : ℕ) (h : IsUnit (n : R)) :
    Etale (n : E.End).mor.hom := by
  simpa only [etale_iff,tangent_natCast]

end Hom

lemma nsmul_infinitesimal (n : ℕ) (x hx) :
    n • E.infinitesimal x hx =
      E.infinitesimal ((n:R)*x) (by rw [mul_pow,hx,mul_zero]) := by
  simpa using (n : E.End).infinitesimal x hx

end OAI.NumberTheory.Transcendence.Modularity.EC
