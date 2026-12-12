module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Short
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
public import OAI.NumberTheory.Transcendence.Modularity.EC.Isogeny
public import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Some geometry of modular parametrizations

Here we record some general facts for use in constructing and exploiting
modular parametrizations for exceptional j-invariants.

In particular we show that a generically dominant parametrization cannot be
infinitely 2-divisible, even geometrically, so its Kummer class is nonzero.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

/-! ## Extending from generic points -/

namespace Extension

open RegularCenter AlgebraicGeometry.Scheme.pt

variable {X Y S : Scheme.{0}}

variable {x y : X}

lemma exists_gen (e : x ≤ y) : ∃ i, (X.ptOs x).map i = X.ptOs y :=
  ⟨(X.presheaf.stalkSpecializes (Scheme.le_iff_specializes.mp e)).hom,
    Scheme.pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk e)⟩

lemma exists_res (e : x ≤ y) : ∃ i, (X.ptOs x).map i = X.ptRes y := by
  obtain ⟨i,hi⟩ := exists_gen e
  exact ⟨_,by rw [X.ptRes_def, ← hi, map_map]⟩

lemma max_apply (f : X ⟶ Y) [Flat f] (hx : IsMax x) : IsMax (f x) := by
  intro y h
  obtain ⟨x',e,rfl⟩ := Flat.generalizingMap f h
  exact (Scheme.le_iff_specializes.mp (hx e)).map f.continuous

lemma flat_algebraMap {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (h : Module.Flat R A) : Flat (Sp.map (algebraMap R A)) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr h)

lemma frac (x : X) [IsDomain (X.Os x)] : ∃ y : X, IsMax y ∧ x ≤ y ∧
    ∃ i, (X.ptOs x).map i = X.ptRes y ∧
      ∃ j, RingHom.comp j i = algebraMap (X.Os x) (FractionRing (X.Os x)) := by
  let a := algebraMap (X.Os x) (FractionRing (X.Os x))
  have : Flat (Sp.map a) := flat_algebraMap (IsLocalization.flat _ (nonZeroDivisors _))
  let q := (X.ptOs x).map a
  have : Flat q.hom := inferInstanceAs (Flat (Sp.map a ≫ (X.ptOs x).hom))
  have le : x ≤ q.support := by
    simpa using Scheme.le_iff_specializes.mpr ((X.ptOs x).specializes_support_map a)
  obtain ⟨i,hi⟩ := exists_res le
  refine ⟨q.support,max_apply q.hom (fun _ _ => (Subsingleton.elim ..).le),le,i,hi,q.evalRes,?_⟩
  apply Scheme.ptOs_map_injective x
  rw [← map_map, hi, ptRes_map_evalRes]

variable [∀ x, IsDomain (X.Os x)] [∀ x, ValuationRing (X.Os x)]

lemma extend [X.IsGermInjective]
    (s : X ⟶ S) (t : Y ⟶ S) [IsProper t]
    (a : ∀ x : X, IsMax x → Y.pt (X.residueField x))
    (ha : ∀ x hx, t.pt (a x hx) = s.pt (X.ptRes x)) :
    ∃ f : X ⟶ Y, ∀ x hx, f.pt (X.ptRes x) = a x hx := by
  -- Extend over valuation rings at all points.
  have loc (x : X) : ∃ b : Y.pt (X.Os x), t.pt b = s.pt (X.ptOs x) ∧
      ∀ y hy i, (X.ptOs x).map i = X.ptRes y → b.map i = a y hy := by
    obtain ⟨y,hy,le,i,hi,j,hj⟩ := frac x
    obtain ⟨b,hb,eq⟩ := lift_pt_of_proper' t i j j.injective hj
      (s.pt (X.ptOs x)) (a y hy) (by rw [ha, ← hi, pt_map])
    refine ⟨b,eq,fun y' hy' i' hi' => ?_⟩
    have le' := (X.ptOs x).specializes_support_map i'
    rw [support_ptOs, hi', support_ptRes] at le'
    have u := Scheme.le_max_of_ge (Scheme.le_iff_specializes.mpr le') le hy
    obtain rfl : y = y' := (Specializes.antisymm u (hy' u)).eq
    obtain rfl : i = i' := Scheme.ptOs_map_injective x (hi.trans hi'.symm)
    exact hb
  choose b hb compat using loc

  have gen {x y : X} {g} (hg : (X.ptOs x).map g = X.ptOs y) :
      (b x).map g = b y := by
    obtain ⟨z,hz,_,i,hi,j,hj⟩ := frac y
    have inj : Function.Injective i := Function.Injective.of_comp
      (show Function.Injective (j.comp i) by rw [hj]; exact IsFractionRing.injective _ _)
    refine eq_pt_of_separated t i inj _ _ (by rw [pt_map,hb,hb, ← pt_map,hg]) ?_
    rw [compat _ _ hz i hi,map_map]
    apply compat
    rw [← map_map,hg,hi]
  obtain ⟨f,hf⟩ := Scheme.exists_hom_of_localPt (fun x => (b x.support).map x.evalOs)
    (by
      intro A B _ _ _ _ x i
      obtain ⟨g,hg⟩ := exists_gen (Scheme.le_iff_specializes.mpr (x.specializes_support_map i))
      rw [← gen hg,map_map,map_map]
      congr 1
      apply Scheme.ptOs_map_injective x.support
      rw [← map_map,hg,ptOs_map_evalOs,← map_map,ptOs_map_evalOs]
    ) s t (by intros; rw [pt_map,hb, ← pt_map,ptOs_map_evalOs])
  refine ⟨f,fun x hx => ?_⟩
  rw [hf]
  exact compat _ _ hx _ (ptOs_map_evalOs _)

end Extension

namespace Geometry
open Scheme.pt

variable {K : Type} [Field K] {Z : Scheme.{0}} {E : EC ℚ}

lemma spQ_point {R : Type} [CommRing R] (a b : (Sp ℚ).pt R) : a = b :=
  Sp.ptEquiv.injective (Subsingleton.elim ..)

lemma spQ_hom (a b : Z ⟶ Sp ℚ) : a = b :=
  Scheme.Hom.ext_pt a b (by intros; exact spQ_point ..)

/-- Componentwise dominance. -/
def DenseOn (f : Z ⟶ E.scheme.X) : Prop := ∀ z, IsMax z → f z = E.generic

open TopologicalSpace

-- As for EC.finite_of_closed.
lemma finite [NoetherianSpace Z] (dim : ∀ x : Z, Order.height x + Order.coheight x = 1)
    {W : Set Z} (hW : IsClosed W) (h : ∀ z ∈ W, ¬ IsMax z) : W.Finite := by
  obtain ⟨s,hs,hc,hi,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  apply hs.sUnion
  intro t ht
  let g := (hi _ ht).genericPoint
  have hg : IsGenericPoint g t := (hi _ ht).isGenericPoint_genericPoint (hc _ ht)
  have hp : 1 ≤ Order.coheight g := Order.one_le_iff_ne_zero.mpr
    (mt Order.coheight_eq_zero.mp (h g ⟨t,ht,hg.mem⟩))
  have hz : Order.height g = 0 := by
    apply le_zero_iff.mp
    rw [← ENat.add_le_add_iff_right (k := 1) (by simp),zero_add]
    exact (add_le_add le_rfl hp).trans_eq (dim g)
  refine (Set.finite_singleton g).subset (fun _ hy => ?_)
  exact ((hg.specializes hy).antisymm (Order.height_eq_zero.mp hz (hg.specializes hy))).eq.symm

lemma hits {F : EC K} (u : Z ⟶ F.scheme.X) [IsProper u]
    (v : F.scheme.X ⟶ E.scheme.X) [UniversallyClosed v]
    (z : Z) (h : (u ≫ v) z = E.generic) :
    Function.Surjective u := by
  have hgen : u z = F.generic := by
    by_contra ne
    have c := v.isClosedMap _ (EC.closed ne)
    rw [Set.image_singleton, ← Scheme.Hom.comp_apply,h] at c
    exact EC.not_closed_generic c
  intro x
  exact (Scheme.le_iff_specializes.mp (F.le_generic x)).mem_closed
    u.isClosedMap.isClosed_range ⟨z,hgen⟩

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma uc : IsIntegralHom (Sp.map (algebraMap ℚ K)) :=
  IsIntegralHom.SpecMap_iff.mpr (fun x => Algebra.IsIntegral.isIntegral x)

lemma closed (a : E.scheme.X.pt K) : IsClosed ({a.support} : Set E.scheme.X) := by
  have : IsIntegralHom (a.hom ≫ E.scheme.π) := by
    rw [spQ_hom (a.hom ≫ E.scheme.π) (Sp.map (algebraMap ℚ K))]
    exact uc
  have := IsIntegralHom.of_comp a.hom E.scheme.π
  change IsClosed ({a.hom (IsLocalRing.closedPoint K : Sp K)} : Set E.scheme.X)
  erw [← Set.image_singleton]
  exact a.hom.isClosedMap {_} isClosed_singleton

lemma lift_surj (s : Z ⟶ Sp K) [IsProper s]
    (g : Z ⟶ E.scheme.X) (m : E.scheme.X ⟶ E.scheme.X) (z : Z) (h : (g ≫ m) z = E.generic) :
    ∃ u, u ≫ E.bc (algebraMap ℚ K) = g ∧ Function.Surjective u := by
  let i := algebraMap ℚ K
  have sq := E.pullback i
  have : IsIntegralHom (E.bc i) := MorphismProperty.of_isPullback
    (P := @IsIntegralHom) sq.flip uc
  have : IsProper m := IsProper.comp_iff.mp
    (by rw [spQ_hom (m ≫ E.scheme.π) E.scheme.π]; infer_instance)
  let u := sq.lift g s (spQ_hom ..)
  have fst : u ≫ E.bc i = g := sq.lift_fst ..
  have : IsProper u := (IsProper.comp_iff (g := (E.map i).scheme.π)).mp (by
    unfold u; rw [sq.lift_snd]; infer_instance)
  exact ⟨u,fst,hits u (E.bc i ≫ m) z (by rw [← Category.assoc,fst,h])⟩

/-- Not geometrically infinitely p-divisible. -/
def Stout (f : Z ⟶ E.scheme.X) : Prop :=
  ∀ p : Nat.Primes, ∃ n : ℕ, ∀ g : Z ⟶ E.scheme.X,
    g ≫ (((p.val^n : ℕ) : E.End).mor.hom) ≠ f

lemma stout [NoetherianSpace Z] (dim : ∀ x : Z, Order.height x + Order.coheight x = 1)
    [IsAlgClosed K] (s : Z ⟶ Sp K) [IsProper s] (hm : ∃ z : Z, IsMax z)
    {f : Z ⟶ E.scheme.X} (h : DenseOn f) : Stout f := by
  let i := algebraMap ℚ K
  let W := f ⁻¹' {(E.lift i 0).support}
  have c := closed (E.lift i 0)
  have := (finite dim (W := W) (c.preimage f.continuous)
    (fun x hx he => EC.not_closed_generic (((h x he).symm.trans hx).symm ▸ c))).to_subtype
  obtain ⟨z,hz⟩ := hm
  intro p
  let n := Nat.card W
  refine ⟨n,fun g eq => ?_⟩
  let d := p.val^n
  obtain ⟨u,hu,hs⟩ := lift_surj s g (d : E.End).mor.hom z (eq.symm ▸ h z hz)

  have sq := E.pullback i
  let a (P : (E.map i).torsion d) :=
    sq.ptLift (E.lift i P.val) (Sp.pt (RingHom.id K)) (spQ_point ..)
  have fst (P) : (E.bc i).pt (a P) = E.lift i P.val := sq.ptLift_fst ..
  have hitsW (P) : ∃ x : W, u x.val = (a P).support := by
    obtain ⟨x,hx⟩ := hs (a P).support
    refine ⟨⟨x,?_⟩,hx⟩
    change f x = _
    rw [← eq, Scheme.Hom.comp_apply, ← hu, Scheme.Hom.comp_apply, hx,
      ← support_pt, fst, ← support_pt, ← EC.Hom.lift_act, EC.Hom.natCast_act,
      show d • P.val = 0 from P.property]
  choose x hx using hitsW
  have count := Nat.card_le_card_of_injective x (by
    intro P Q e
    have same : a P = a Q := rational_ext _ (sq.ptLift_snd ..) (sq.ptLift_snd ..) (by
      rw [← hx, ← hx, e])
    exact Subtype.ext (E.lift_injective i (by rw [← fst, ← fst, same])))
  rw [EC.card_torsion _ (Nat.cast_ne_zero.mpr (pow_ne_zero n p.2.ne_zero))] at count
  have lt : n < d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.2.two_le n)
  exact not_le.mpr (lt.trans_le (Nat.le_self_pow (by decide) d)) count

end Geometry

namespace Geometry
open Scheme.pt LLC Extension
variable {m : Lvl} {E : EC ℚ} {K : Type} [Field K]

def HasGeneric (E : EC ℚ) (m : Lvl) : Prop :=
  ∀ {F : Type} [Field F] (x : (X m).pt F), IsMax x.support →
    ∃ y : E.scheme.X.pt F, y.support = E.generic

lemma dim [CharZero K] (x : Fiber (X m) K) :
    Order.height x + Order.coheight x = 1 := by
  rw [← (Fiber.snd _ K).rdim_eq,rdim_X,Nat.cast_one]

lemma dom [CharZero K] (x : Fiber (X m) K) :
    IsDomain ((Fiber (X m) K).Os x) := IsRegularLocalRing.isDomain _

lemma fiber_max [CharZero K] [Model] :
    ∃ x : Fiber (X m) K, IsMax x := by
  obtain ⟨y,_⟩ := (Fiber.xmap K (jm m)).surjective (Fiber.ofPt (POne.fin 0))
  have := dom y
  obtain ⟨x,hx,_⟩ := frac y
  exact ⟨x,hx⟩

lemma overQ (h : HasGeneric E m) :
    ∃ f : Fiber (X m) ℚ ⟶ E.scheme.X, DenseOn f := by
  let Z := Fiber (X m) ℚ
  have : Flat (Fiber.fst (X m) ℚ) := by
    refine MorphismProperty.of_isPullback (P := @Flat) (Fiber.isPullback ..).flip ?_
    rw [Subsingleton.elim (LLC.toZ _) (Sp.map (algebraMap ℤ ℚ))]
    exact flat_algebraMap (IsLocalization.flat _ (nonZeroDivisors ℤ))
  choose a ha using fun x (hx : IsMax x) =>
    h ((Fiber.fst _ _).pt (Z.ptRes x)) (by
      rw [support_pt,support_ptRes]; exact max_apply _ hx)
  have : ∀ x, IsDomain (Z.Os x) := dom
  have val (x) : ValuationRing (Z.Os x) := by
    have := Scheme.isPrincipalIdealRing_os_of_regular (x := x)
      (by rw [← dim x]; exact le_add_self)
    rw [ValuationRing.iff_local_bezout_domain]
    exact ⟨inferInstance,inferInstance⟩
  obtain ⟨f,hf⟩ := extend (X := Z) (Fiber.snd _ _) E.scheme.π a (fun _ _ => spQ_point ..)
  exact ⟨f,fun x hx => by simpa [← hf x hx] using ha x hx⟩

lemma exists_map [Model] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    (h : HasGeneric E m) :
    ∃ f : Fiber (X m) K ⟶ E.scheme.X, Stout f ∧
      ∀ g : K →+* K, Fiber.bmap (X m) g ≫ f = f := by
  obtain ⟨u,hu⟩ := overQ h
  let i := algebraMap ℚ K
  have : Flat (Sp.map i) := flat_algebraMap inferInstance
  refine ⟨Fiber.bmap _ i ≫ u, stout dim (Fiber.snd _ K) fiber_max (fun x hx =>
    hu _ (max_apply (Fiber.bmap _ i) hx)), fun g => ?_⟩
  rw [← Fiber.bmap_comp_assoc, Subsingleton.elim (g.comp i) i]

variable [CharZero K] {i : ℚ →+* K} {P : (E.map i).Pt}

lemma x_descend {k : Type} [Field k] (j : k →+* K)
    (a : E.scheme.X.pt k) [IsClosedImmersion a.hom]
    (h : a.map j = E.lift i P) (hp : P.IsAff) : IsAlgebraic ℚ P.x := by
  obtain ⟨g,Q,rfl⟩ := E.exists_lift a
  let := g.toAlgebra
  have : Module.Finite ℚ k := by
    rw [← RingHom.finite_algebraMap]
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom g)).mp
    change IsFinite (Sp.map g)
    rw [spQ_hom (Sp.map g) ((E.lift g Q).hom ≫ E.scheme.π),
      IsFinite.iff_isProper_and_isAffineHom]
    exact ⟨inferInstance,inferInstance⟩
  rw [EC.map_lift] at h
  obtain rfl : i = j.comp g := Subsingleton.elim ..
  obtain rfl := E.lift_injective _ h
  change IsAlgebraic ℚ (Q.map j).x
  rw [((EC.Pt.isAff_map_iff _).mp hp).x_map]
  let f : k →ₐ[ℚ] K := { j with
    commutes' := RingHom.congr_fun (Subsingleton.elim (j.comp (algebraMap ℚ k)) (algebraMap ℚ K))}
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ) Q.x).map f).isAlgebraic

lemma generic_of_x (hp : P.IsAff) (hx : Transcendental ℚ P.x) :
    (E.lift i P).support = E.generic := by
  by_contra ne
  let y := E.lift i P
  have : IsClosedImmersion (E.scheme.X.ptRes y.support).hom :=
    isClosed_singleton_iff_isClosedImmersion.mp (EC.closed ne)
  exact hx (x_descend _ _ (ptRes_map_evalRes y) hp)

end Geometry

namespace Geometry

/-! ## Tuning the level and generic point -/

open LLC

variable {K : Type} [Field K] [CharZero K]

open Finset in
/-- Pair 1−ζ^j with 1−ζ^{−j}. By taking ζ of order 2n we can find √n
even when n is even. -/
lemma radical (k : ℕ) {z : K} (h : IsPrimitiveRoot z (k+1+k+1))
    (s : IsSquare z) : IsSquare ((k:K)+1) ∧ IsSquare (-1 : K) := by
  have half : z^(k+1) = -1 := by
    apply IsPrimitiveRoot.eq_neg_one_of_two_right
    rw [show k+1+k+1 = (k+1)*2 by omega] at h
    simpa using h.pow_of_dvd (by exact k.succ_ne_zero) (dvd_mul_right (k+1) 2)
  have minus : IsSquare (-1:K) := half ▸ s.pow (k+1)
  refine ⟨?_,minus⟩
  have e := h.prod_one_sub_pow_eq_order
  rw [prod_range_add, prod_range_succ, half, show (1:K) - -1 = 2 by ring, mul_comm _ 2,
    mul_assoc, ← prod_range_reflect (fun i => 1 - z ^ (i+1)) k,
    ← prod_mul_distrib, show ((k+1+k:ℕ) : K)+1 = 2*(k+1) by push_cast; ring] at e
  rw [← mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) e]
  refine prod_induction _ _ (fun _ _ => IsSquare.mul) IsSquare.one ?_
  intro i hi
  rw [mem_range] at hi
  let a := k-1-i+1
  let b := k+1+i+1
  change IsSquare ((1-z^a)*(1-z^b))

  have id : z^a*z^b = 1 := by rw [← pow_add, show a+b = k+1+k+1 by omega, h.pow_eq_one]
  rw [show (1-z^a)*(1-z^b) = (-1*z^a)*(1-z^b)^2 by linear_combination (z^b-1)*id]
  exact (minus.mul (s.pow _)).mul (IsSquare.sq _)

lemma rad {m : Lvl} (x : (X m).pt K) (n r : ℕ) (e : m.val = 4*n*r) :
    IsSquare (n:K) ∧ IsSquare (-1:K) := by
  cases n with
  | zero => exact (m.ne (by simpa using e)).elim
  | succ k =>
    push_cast
    apply radical k ((vol x).prim.pow m.pos
      (show m.val = (r*2)*(k+1+k+1) by rw [e]; ring))
    rw [pow_mul]
    exact IsSquare.sq _

lemma tune {d : ℚ} (hd : d ≠ 0) :
    ∃ m : Lvl, 2 ∣ m.val ∧ 5 ∣ m.val ∧
      ∀ {F : Type} [Field F] [CharZero F], (X m).pt F → IsSquare (d:F) := by
  let n := d.num.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hd)
  let m : Lvl := ⟨20*(n*d.den),by positivity,Or.inl (dvd_mul_of_dvd_left (by decide) _)⟩
  refine ⟨m,dvd_mul_of_dvd_left (by decide) _, dvd_mul_of_dvd_left (by decide) _,?_⟩
  intro F _ _ x
  obtain ⟨a,b⟩ := rad x n (5*d.den) (by dsimp [m]; ring)
  rw [← Rat.num_div_den d]
  push_cast
  refine IsSquare.div ?_ (rad x d.den (5*n) (by dsimp [m]; ring)).1
  rcases show d.num = n ∨ d.num = -(n:ℤ) by omega with e|e <;> rw [e]
  · simpa using a
  · simpa using b.mul a

lemma rich_short {m : Lvl} (d : 2 ∣ m.val) (f : 5 ∣ m.val)
    {x : (X m).pt K} (hx : IsMax x.support) {α : Mark m K} (h : Models x α)
    {a b : K} (s : Short α.E a b) : Exceptional.Rich K := by
  have full := h.full_rat
  let e := (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).symm.toAddEquiv
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact s.rich ((h.generic.mpr hx).extendScalars ℚ)
    (full.restrict d 1 (by decide)) ((α.restrict d).killed 1)
    ((α.restrict f).mark.comp e) ((full.restrict f).injective.comp e.injective)

lemma four_hasGeneric {E : EC ℚ} {a b : ℚ} (s : Short E a b)
    (h : Four E.j) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ m, HasGeneric E m := by
  obtain ⟨d,hd,key⟩ := Exceptional.parametrize h ha hb s.j_eq
  obtain ⟨m,h₂,h₅,sq⟩ := tune hd
  refine ⟨m,?_⟩
  intro F _ u hu
  obtain ⟨_,α,hα⟩ := Models.of_generic hu
  obtain ⟨_,_,_,t,⟨σ⟩⟩ := Short.normalize α.E
  obtain ⟨x,y,hx,e⟩ := key F (rich_short h₂ h₅ hu (hα.transport σ.symm) t) (sq u)
  obtain ⟨P,hp,rfl,_⟩ := (s.map (algebraMap ℚ F)).point e
  exact ⟨_,generic_of_x hp hx⟩

end Geometry
end OAI.NumberTheory.Transcendence.Modularity.Switch
