module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse

import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Devissage
import OAI.NumberTheory.Transcendence.Shared.CohenMacaulay
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme

/-!
# Cutting at K₀ level

For potentially non-proper intermediate cuts, expand iterated first differences on G₀ as
an alternating sum of terms, at each step choosing kernel (minus sign) or cokernel
(plus sign) of multiplication by the cutting section. For total cuts given locally by
regular sequences only the pure cokernel path contributes.

This completes `CycleIntersection`. We also deduce the transverse intersection rule.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Function
open RingTheory.Sequence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {X : Scheme.{0}}

namespace CuttingK

lemma iso (I : X.IdealSheafData) (y : I.subscheme) :
    Nonempty ((X.Os (I.subschemeι y) ⧸ I.stalk (I.subschemeι y)) ≃+* I.subscheme.Os y) := by
  rw [← I.ker_mapOs_subschemeι]
  exact ⟨RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective y)⟩

lemma dim (I : X.IdealSheafData) (y : I.subscheme) :
    ringKrullDim (X.Os (I.subschemeι y) ⧸ I.stalk (I.subschemeι y)) = Order.coheight y := by
  rw [ringKrullDim_eq_of_ringEquiv (iso I y).some, ← Scheme.height_maximalIdeal_os,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

lemma minimal {x : X} (h : IsClosed ({x} : Set X)) : IsMin x := by
  intro y hy
  have e : y = x := (Scheme.le_iff_specializes.mp hy).mem_closed h rfl
  exact le_of_eq e.symm

lemma dim_zero (I : X.IdealSheafData)
    (h : ∀ y ∈ I.support, IsClosed ({y} : Set X)) {y : X} (hy : y ∈ I.support) :
    ringKrullDim (X.Os y ⧸ I.stalk y) = 0 := by
  obtain ⟨y,rfl⟩ := I.range_subschemeι.ge hy
  rw [dim, Order.coheight_eq_zero.mpr]
  · rfl
  · intro z hz
    have e := I.subschemeι.isEmbedding.isInducing
    exact e.specializes_iff.mp
      (minimal (h _ (I.range_subschemeι.le ⟨z,rfl⟩)) (e.specializes_iff.mpr hz))

lemma dim_ge {k : Type} [Field k] (f : X ⟶ Sp k) [LocallyOfFiniteType f]
    (I : X.IdealSheafData) {x y : X} (hx : x ∈ I.support) (hy : y ∈ I.support)
    (hle : y ≤ x) (hc : IsClosed ({y} : Set X)) :
    Order.height x ≤ ringKrullDim (X.Os y ⧸ I.stalk y) := by
  obtain ⟨y,rfl⟩ := I.range_subschemeι.ge hy
  obtain ⟨x,rfl⟩ := I.range_subschemeι.ge hx
  rw [dim, I.subschemeι.height_of_isClosedImmersion]
  have h : y ≤ x := I.subschemeι.isEmbedding.isInducing.specializes_iff.mp hle
  have hh := (I.subschemeι ≫ f).height_le_height_add_coheight h
  rw [← I.subschemeι.height_of_isClosedImmersion y,
    Order.height_eq_zero.mpr (minimal hc), zero_add] at hh
  exact WithBot.coe_le_coe.mpr hh

lemma regular_quot {R : Type} [CommRing R] (I J : Ideal R)
    [IsRegularLocalRing (R ⧸ I)] {rs : List R}
    (e : J = I ⊔ Ideal.ofList rs) (hne : J ≠ ⊤)
    (hd : ringKrullDim (R ⧸ J) + rs.length ≤ ringKrullDim (R ⧸ I)) :
    IsWeaklyRegular (R ⧸ I) rs := by
  subst J
  have eq : Ideal.ofList (rs.map (algebraMap R (R ⧸ I))) =
      (Ideal.ofList rs).map (Ideal.Quotient.mk I) := by
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]
    congr 1
    ext x
    exact List.mem_map
  apply (isWeaklyRegular_map_algebraMap_iff (R ⧸ I) _ _).mp
  refine ((Shared.CohenMacaulay.of_regular _).regular ?_ ?_).1.toIsWeaklyRegular
  · rw [eq, ← Ideal.Quotient.nontrivial_iff]
    have := Ideal.Quotient.nontrivial_iff.mpr hne
    exact (DoubleQuot.quotQuotEquivQuotSup I _).symm.injective.nontrivial
  · rw [eq, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I _),
      List.length_map]
    exact hd

/-! ## First differences of coherent sheaves -/

abbrev Sect (L : X.Line) := {s : X.Raw // L.Reg s}

variable {L : X.Line}

def mult (s : Sect L) (M : SheafM X) : (M.twist L⁻¹).Hom M where
  stalk x := (show X.𝒪 x from s.1 x) • (LinearMap.id : M x →ₗ[X.𝒪 x] M x)
  good := Sheets.map_of_regAt fun x m h => by
    have := ModSh.TwRegAt.smul (M := M) (K := L⁻¹) h (s.2 x)
    rw [mul_inv_cancel, ModSh.twRegAt_one] at this
    exact this

abbrev cok (s : Sect L) (M : SheafM X) := (mult s M).range.quotient

abbrev ker (s : Sect L) (M : SheafM X) := (mult s M).ker.mod

open scoped Pointwise in
lemma quot_equiv (s : Sect L) (M : SheafM X) (x : X) :
    Nonempty (QuotSMulTop (show X.𝒪 x from s.1 x) (M x) ≃ₗ[X.𝒪 x] cok s M x) := by
  refine ⟨Submodule.quotEquivOfEq _ _ ?_⟩
  ext z
  change (∃ y ∈ (⊤ : Submodule (X.𝒪 x) (M x)), s.1 x • y = z) ↔
         ∃ y : M x, s.1 x • y = z
  simp

variable {M : SheafM X}

lemma cok_supp {s : Sect L} {x : X} (h : x ∈ supp (cok s M)) :
    x ∈ supp M ∧ ¬IsUnit (s.1 x) := by
  refine ⟨(SES.sub _).right h,fun hu => ?_⟩
  exact (len_zero _).mp (len_coker_surj _ _ hu.smul_bijective.surjective) h

lemma ker_not_supp {s : Sect L} {x : X} (h : IsSMulRegular (M x) (s.1 x)) :
    x ∉ supp (ker s M) := by
  have : Subsingleton (ker s M x) := ⟨fun a b => Subtype.ext (h
    ((show s.1 x • a.1 = (0 : M x) from a.2).trans
      (show s.1 x • b.1 = (0 : M x) from b.2).symm))⟩
  exact not_nontrivial _

lemma ker_supp {s : Sect L} {x : X} (h : x ∈ supp (ker s M)) :
    x ∈ supp M ∧ ¬IsUnit (s.1 x) :=
  ⟨show x ∈ supp (M.twist L⁻¹) from (SES.range (mult s M)).left h, fun hu => ker_not_supp hu.smul_bijective.injective h⟩

def vals (l : List (Sect L)) (x : X) : List (X.Os x) := l.map (fun s => s.1 x)

abbrev Gen (M : SheafM X) := X.𝒪.self.Hom M

def ann (u : Gen M) (x : X) : Ideal (X.Os x) := LinearMap.ker (u x)

lemma ann_ne_top (u : Gen M) (x : X) (hu : Surjective (u x)) (h : x ∈ supp M) :
    ann u x ≠ ⊤ := by
  intro e
  have h0 (a : X.Os x) : u x a = 0 := by
    change a ∈ ann u x
    rw [e]; trivial
  obtain ⟨z,hz⟩ := @exists_ne _ h 0
  obtain ⟨a,rfl⟩ := hu z
  exact hz (h0 a)

def qgen (s : Sect L) (u : Gen M) : Gen (cok s M) :=
  (mult s M).range.mkQ.comp u

lemma ann_cok (s : Sect L) (u : Gen M) (x : X) (hu : Surjective (u x)) :
    ann (qgen s u) x = ann u x ⊔ Ideal.span {s.1 x} := by
  ext a
  refine (Submodule.Quotient.mk_eq_zero (x := u x a) ((mult s M).range x)).trans ?_
  change (∃ y : M x, s.1 x • y = u x a) ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := hu y
    change X.Os x at b
    refine ⟨a - s.1 x * b, ?_, _, Ideal.mem_span_singleton.mpr ⟨b,rfl⟩,
      sub_add_cancel ..⟩
    change X.𝒪.self.stalk x at a b
    change u x (a - (show X.𝒪 x from s.1 x) • b) = 0
    rw [map_sub, map_smul, hy, sub_self]
  · rintro ⟨c,hc,b,hb,rfl⟩
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hb
    change u x c = 0 at hc
    exact ⟨u x d,by rw [map_add, hc, zero_add]; exact (map_smul (u x) (s.1 x) d).symm⟩

variable [IsLocallyNoetherian X]

lemma cok_fp (s : Sect L) (hm : M.FP) : (cok s M).FP :=
  .coker _ (hm.twist _).qc hm

lemma ker_fp (s : Sect L) (hm : M.FP) : (ker s M).FP :=
  .ker _ (hm.twist _) hm.qc

def diff (L : X.Line) : AddMonoid.End (G0 X) :=
  show G0 X →+ G0 X from .id _ - G0.twist (L⁻¹)

lemma diff_steps (s : Sect L) (hm : M.FP) (n : ℕ) :
    (diff L ^ (n+1)) (G0.mk hm) =
    (diff L ^ n) (G0.mk (cok_fp s hm)) - (diff L ^ n) (G0.mk (ker_fp s hm)) := by
  rw [pow_succ, ← map_sub]
  apply congrArg (diff L ^ n)
  change G0.mk hm - G0.twist _ _ = _
  have h := SES.sub (mult s M).range
  rw [G0.twist_mk, G0.relation h (h.fp hm (cok_fp s hm)) hm (cok_fp s hm),
    G0.relation (SES.range (mult s M)) (ker_fp s hm) _ (h.fp hm (cok_fp s hm))]
  abel

lemma vanish (l : List (Sect L)) (hm : M.FP)
    (h : ∀ x ∈ supp M, (∀ s ∈ l, ¬IsUnit (s.1 x)) → False) :
    (diff L ^ l.length) (G0.mk hm) = 0 := by
  induction l generalizing M with
  | nil =>
    have hz : G0.mk hm = 0 := KGroup.mk_zero _ fun x =>
      not_nontrivial_iff_subsingleton.mp (fun hx => h x hx (by simp))
    rw [hz,map_zero]
  | cons s l ih =>
    refine (diff_steps s hm _).trans ?_
    rw [ih, ih, sub_zero]
    · intro x hx he
      exact h x (ker_supp hx).1 (List.forall_mem_cons.mpr ⟨(ker_supp hx).2,he⟩)
    · intro x hx he
      exact h x (cok_supp hx).1 (List.forall_mem_cons.mpr ⟨(cok_supp hx).2,he⟩)

lemma of_gen (I : X.IdealSheafData) (hm : M.FP) (u : Gen M)
    (hu : ∀ x, Surjective (u x)) (he : ∀ x, I.stalk x = ann u x) :
    G0.mk hm = G0.closed I := by
  have h : idealSub I = u.ker := ModSh.Sub.ext (funext he)
  refine (G0.mk_bij (closedMod_fp I) hm ((idealSub I).liftQ u h.le)
    (fun x => ⟨?_,?_⟩)).symm
  · rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨a,rfl⟩ := (idealSub I).mkQ_surjective x a
    exact fun ha => (Submodule.Quotient.mk_eq_zero _).mpr (h.ge x ha)
  · intro y
    obtain ⟨a,rfl⟩ := hu x y
    exact ⟨(idealSub I).mkQ x a,rfl⟩

open IsLocalRing in
lemma iter (I : X.IdealSheafData) (l : List (Sect L))
    (hm : M.FP) (u : Gen M) (hu : ∀ x, Surjective (u x))
    (he : ∀ x, I.stalk x = ann u x ⊔ Ideal.ofList (vals l x))
    (hr : ∀ x ∈ I.support, IsWeaklyRegular (M x) (vals l x)) :
    (diff L ^ l.length) (G0.mk hm) = G0.closed I := by
  induction l generalizing M with
  | nil =>
    rw [List.length_nil, pow_zero]
    exact of_gen I hm u hu (by simpa [vals] using he)
  | cons s l ih =>
    have step (x) (hx : x ∈ I.support) := (isWeaklyRegular_cons_iff _ (s.1 x)
      (vals l x)).mp (hr x hx)
    rw [List.length_cons, diff_steps s, vanish l (ker_fp s hm), sub_zero]
    · refine ih _ (qgen s u) (fun x => ((mult s M).range.mkQ_surjective x).comp (hu x))
        (fun x => ?_) (fun x hx => ?_)
      · rw [he, ann_cok _ _ _ (hu x), sup_assoc, ← Ideal.ofList_cons]
        rfl
      · exact ((quot_equiv s M x).some.isWeaklyRegular_congr _).mp (step x hx).2
    · intro x hx h
      obtain ⟨hs, hn⟩ := ker_supp hx
      have hi : x ∈ I.support := by
        rw [I.mem_support_iff_stalk_le, he]
        refine sup_le (le_maximalIdeal (ann_ne_top _ _ (hu x) hs)) (Ideal.span_le.mpr ?_)
        intro a ha
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hn
        · exact h _ ht
      exact ker_not_supp (step x hi).1 hx

lemma closed (h : KRegular X) (I J : X.IdealSheafData) (l : List (Sect L))
    (he : ∀ x, I.stalk x = J.stalk x ⊔ Ideal.ofList (vals l x))
    (hr : ∀ x ∈ I.support, IsWeaklyRegular (X.Os x ⧸ J.stalk x) (vals l x)) :
    ((K0.difference L : _ → _)^[l.length]) (K0.closed J) = K0.closed I := by
  have compat (y : G0 X) (n : ℕ) :
      G0.resolve X ((diff L ^ n) y) =
        ((K0.difference L : _ → _)^[n]) (G0.resolve X y) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', iterate_succ_apply', ← ih]
      generalize hpow : diff L ^ n = p
      change G0.resolve X (p y - G0.twist (L⁻¹) (p y)) = _
      rw [map_sub, h.resolve_twist, K0.difference_apply]
  rw [K0.closed, K0.closed, ← compat]
  refine congrArg _ (iter I l _ (idealSub J).mkQ (idealSub J).mkQ_surjective
    (fun x => ?_) hr)
  have eq : ann (idealSub J).mkQ x = J.stalk x :=
    SetLike.ext fun _ => Submodule.Quotient.mk_eq_zero _
  rw [eq, he]

omit [IsLocallyNoetherian X] in
lemma mem_point_mul {x y : X} (s : Sect L) (hx : IsUnit (s.1 x)) (a : X.Os y)
    (h : s.1 y * a ∈ (pointIdeal x).stalk y) : a ∈ (pointIdeal x).stalk y := by
  by_cases he : (pointIdeal x).stalk y = ⊤
  · rw [he]; trivial
  obtain ⟨u,hu⟩ := L.exists_frame y
  obtain ⟨t,ht,rfl⟩ := X.exists_regAt a
  have le := (point_support _ _).mp ((pointIdeal x).mem_support_iff_stalk_ne_top.mpr he)
  have h' := mem_point le ((X.regAt_𝒪.mp (hu.frame_iff.mp (s.2 y))).mul ht)
  apply (mem_point le ht).mpr
  intro hn
  apply h'.mp
  swap
  · change IsUnit ((show X.Os x from (u⁻¹).val x) * s.1 x * t x)
    exact (((u⁻¹).isUnit.map (Pi.evalRingHom _ x)).mul hx).mul hn
  · change (show X.Os y from (u⁻¹).val y) * s.1 y * t y ∈ _
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ h

lemma cut (h : KRegular X) (x : X) (s : Sect L) (hx : IsUnit (s.1 x))
    (I : X.IdealSheafData) (he : ∀ y, I.stalk y = (pointIdeal x).stalk y ⊔ Ideal.span {s.1 y}) :
    K0.difference L (K0.prime x) = K0.closed I := by
  refine closed h I (pointIdeal x) [s] (fun y => by simp [he, vals, Ideal.ofList]) ?_
  intro y _
  apply (isWeaklyRegular_singleton_iff _ (s.1 y)).mpr
  intro a b hab
  rw [← sub_eq_zero]
  have hz : s.1 y • (a - b) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr hab
  generalize a - b = c at *
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective c
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_point_mul s hx c (Ideal.Quotient.eq_zero_iff_mem.mp hz))

end CuttingK

open CuttingK

public theorem CycleIntersection.assemblyStep : CycleIntersection where
  dvr S _ _ _ := (resolves S.π).primeLaw
  pull_open hs _ _ hy f _ := hs.pull_open hy f
  field S _ _ := by
    have h := (resolves S.π).regular
    refine ⟨(resolves S.π).primeLaw, Lead.filt_zero h, fun r => Lead.fundamental,
      fun x _ s hs => cut h x ⟨s,hs⟩, ?_⟩
    intro x n L s hs I he hd hf hr
    let l : List (Sect L) := List.ofFn fun j => ⟨s j,hs j⟩
    have eq (y) : I.stalk y = (pointIdeal x).stalk y ⊔ Ideal.ofList (vals l y) := by
      rw [he, Ideal.ofList]
      congr 2
      ext
      simp [vals,l]
    rw [← show l.length = n from List.length_ofFn]
    apply closed h I _ l eq
    intro y hy
    have hne := I.mem_support_iff_stalk_ne_top.mp hy
    have hpy : y ∈ (pointIdeal x).support :=
      (pointIdeal x).mem_support_iff_stalk_ne_top.mpr
        (ne_top_of_le_ne_top hne (by rw [he]; exact le_sup_left))
    have := hr y hy
    apply regular_quot _ _ (eq y) hne
    rw [dim_zero I hf hy, zero_add, show (vals l y).length = n from by simp [vals,l]]
    have hx := (point_support x x).mpr le_rfl
    simpa only [hd, WithBot.coe_natCast] using dim_ge S.π _
      hx hpy ((point_support _ _).mp hpy) (hf _ hy)

namespace Transverse

section

variable {R : Type} [CommRing R]
open TensorProduct

variable {M V N : Type} [AddCommGroup M] [AddCommGroup V] [AddCommGroup N]
  [Module R M] [Module R V] [Module R N]
variable {rs : List R}

open Submodule

lemma qinj (i : M →ₗ[R] V) (p : V →ₗ[R] N) (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Surjective p) (hn : IsWeaklyRegular N rs) :
    Function.Injective (mapQ _ _ _ (smul_top_le_comap_smul_top (Ideal.ofList rs) i)) := by
  have h₁ : Function.Exact (0 : M →ₗ[R] M) i := fun y =>
    ⟨fun hy => ⟨y,(hi ((map_zero i).trans hy.symm))⟩, by rintro ⟨z,rfl⟩; exact map_zero i⟩
  have e := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last h₁ h hp hn
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z,rfl⟩ := (e y).mp hy
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

lemma earlier [Module.Free R V] (hr : IsWeaklyRegular R rs)
    (i : M →ₗ[R] V) (p : V →ₗ[R] N) (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Surjective p) (hn : IsWeaklyRegular N rs) :
    IsWeaklyRegular M rs := by
  have hv : IsWeaklyRegular V rs :=
    ((TensorProduct.lid R V).isWeaklyRegular_congr _).mp hr.isWeaklyRegular_rTensor
  refine ⟨fun j hj => ?_⟩
  have ht : IsWeaklyRegular N (rs.take j) :=
    ((isWeaklyRegular_append_iff N (rs.take j) (rs.drop j)).mp
      (by rwa [List.take_append_drop])).1
  exact IsSMulRegular.of_injective _ (qinj i p hi h hp ht) (hv.regular_mod_prev j hj)

variable {S : Type} [CommRing S] [Algebra R S]

lemma tinj (i : M →ₗ[R] V) (p : V →ₗ[R] N) (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Surjective p) (hn : IsWeaklyRegular N rs)
    (hs : Surjective (algebraMap R S))
    (he : RingHom.ker (algebraMap R S) = Ideal.ofList rs) :
    Function.Injective (i.lTensor S) := by
  let e : (R ⧸ Ideal.ofList rs) ≃ₗ[R] S := by
    rw [← he]
    exact (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs).toLinearEquiv
  let b (D : Type) [AddCommGroup D] [Module R D] :=
    (quotTensorEquivQuotSMul D (Ideal.ofList rs)).symm.trans
      (TensorProduct.congr e (LinearEquiv.refl R D))
  have sq x : (i.lTensor S) (b M x) =
      b V (mapQ _ _ _ (smul_top_le_comap_smul_top (Ideal.ofList rs) i) x) := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [b]
  intro x y hxy
  obtain ⟨x,rfl⟩ := (b M).surjective x
  obtain ⟨y,rfl⟩ := (b M).surjective y
  rw [sq, sq] at hxy
  exact congrArg _ (qinj i p hi h hp hn ((b V).injective hxy))

end

variable {Y : Scheme.{0}}

def clean (f : Y ⟶ X) (N : SheafM X) : Prop :=
  ∀ y : Y, ∃ rs : List (X.𝒪 (f y)),
    RingHom.ker (f.map𝒪 y) = Ideal.ofList rs ∧
    IsWeaklyRegular (X.𝒪 (f y)) rs ∧ IsWeaklyRegular (N (f y)) rs

lemma pullTest (f : Y ⟶ X) [IsClosedImmersion f] : PullTest f (clean f) := by
  intro M V N i p e hv hn
  refine ⟨fun y => ?_, e.pull _ (fun y => ?_)⟩
  · obtain ⟨rs,he,hr,hn⟩ := hn y
    have := (hv (f y)).free
    exact ⟨rs,he,hr,earlier hr _ _ (e.inj _) (e.exact _) (e.surj _) hn⟩
  · obtain ⟨_,he,_,hn⟩ := hn y
    let := (f.map𝒪 y).toAlgebra
    exact tinj _ _ (e.inj _) (e.exact _) (e.surj _) hn (f.stalkMap_surjective y) he

open IsLocalRing

variable {k : Type} [Field k] {a b : ℕ}

lemma emb (p : X ⟶ Sp k) (h : SmoothOfRelativeDimension a p) (x : X) :
    Order.height x + embeddingDim (X.Os x) = a := by
  have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp h).1
  have := p.isRegularLocalRing x
  rw [← Scheme.coheight_of_regular, ← p.rdim_eq,
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp h).2 x]

lemma closed_dim (Z : X.IdealSheafData) (p : Z.subscheme ⟶ Sp k)
    (h : SmoothOfRelativeDimension a p) {x : X} (hx : x ∈ Z.support) :
    IsRegularLocalRing (X.Os x ⧸ Z.stalk x) ∧
      ∃ d : ℕ, ringKrullDim (X.Os x ⧸ Z.stalk x) = d ∧ Order.height x + d = a := by
  obtain ⟨y,rfl⟩ := Z.range_subschemeι.ge hx
  have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp h).1
  have := p.isRegularLocalRing y
  rw [Z.subschemeι.height_of_isClosedImmersion,
    ringKrullDim_eq_of_ringEquiv (iso Z y).some]
  exact ⟨IsRegularLocalRing.of_ringEquiv (iso Z y).some.symm, _,
    IsRegularLocalRing.dim_eq _, emb p h y⟩

lemma exists_regular {R S : Type} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S]
    (f : R →+* S) (hf : Surjective f) :
    ∃ rs : List R, RingHom.ker f = Ideal.ofList rs ∧ IsWeaklyRegular R rs ∧
      embeddingDim S + rs.length = embeddingDim R := by
  obtain ⟨x,hx,_⟩ := IsRegularLocalRing.exists_ker_eq_span f hf
  let rs := List.ofFn fun i => (x i).1
  have e : RingHom.ker f = Ideal.ofList rs := by
    refine hx.trans (congrArg (Ideal.span) ?_)
    ext r
    exact List.mem_ofFn.symm
  have ed : embeddingDim S + rs.length = embeddingDim R := by
    rw [add_comm, embeddingDim_eq f hf, List.length_ofFn]
  refine ⟨_,e,((Shared.CohenMacaulay.of_regular R).regular ?_ ?_).1.toIsWeaklyRegular,ed⟩
  · rw [← e]
    exact RingHom.ker_ne_top _
  · rw [← e, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf),
      IsRegularLocalRing.dim_eq, IsRegularLocalRing.dim_eq R]
    exact_mod_cast ed.le

public theorem assemblyStep : Transverse where
  pull {k} _ {X Y} hx hy {a b} sx sy i hi Z hz ht := by
    have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp sx).1
    have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp sy).1
    apply (pullTest i.hom).pull_closed (resolves X.π) (resolves Y.π).regular
    intro y
    let x := i.hom y
    have hi' : Surjective (i.hom.mapOs y) := i.hom.stalkMap_surjective y
    have := X.π.isRegularLocalRing x
    have := Y.π.isRegularLocalRing y
    obtain ⟨rs,e,hr,ed⟩ := exists_regular _ hi'
    refine ⟨rs,e,hr,?_⟩
    change IsWeaklyRegular (X.X.Os x ⧸ Z.stalk x) rs
    by_cases h : x ∈ Z.support
    swap
    · rw [Z.mem_support_iff_stalk_ne_top, not_not] at h
      rw [h]
      exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _⟩
    have h' : y ∈ (Z.comap i.hom).support := by rw [Z.support_comap]; exact h
    obtain ⟨_,d,hd,hd0⟩ := closed_dim _ _ ht h'
    rw [Nat.cast_zero, add_eq_zero, Nat.cast_eq_zero] at hd0
    rw [hd0.2, Nat.cast_zero] at hd
    obtain ⟨hreg,d',hd',hd'a⟩ := closed_dim _ _ hz h
    have ht0 : Order.height x = 0 := (i.hom.height_of_isClosedImmersion y).trans hd0.1
    rw [ht0, zero_add, Nat.cast_inj] at hd'a
    rw [hd'a] at hd'
    have hl : rs.length = a := by
      have h₁ := emb X.π sx x
      have h₂ := emb Y.π sy y
      rw [ht0,zero_add,Nat.cast_inj] at h₁
      rw [hd0.1,zero_add,Nat.cast_inj] at h₂
      rw [h₂,h₁] at ed
      exact Nat.add_left_cancel ed
    let I := (Z.comap i.hom).stalk y
    let J := I.comap (i.hom.mapOs y)
    have hJ : J = Z.stalk x ⊔ Ideal.ofList rs := by
      unfold J I
      rw [Z.stalk_comap, Ideal.comap_map_of_surjective _ hi', ← e]
      rfl
    let φ : (X.X.Os x ⧸ J) ≃+* (Y.X.Os y ⧸ I) :=
      RingEquiv.ofBijective (Ideal.quotientMap I (i.hom.mapOs y) le_rfl)
        ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hi'⟩
    apply regular_quot _ _ hJ
    · rw [← Ideal.Quotient.nontrivial_iff]
      exact φ.symm.injective.nontrivial
    · rw [ringKrullDim_eq_of_ringEquiv φ, hd, hd', hl, zero_add]

end Transverse

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
