module

import Mathlib.RingTheory.RootsOfUnity.Complex

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale
public import OAI.NumberTheory.Transcendence.Deep.Kummer.Torsor
public import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-!
# Picard and étale H¹

We prove that `frameEt` identifies isomorphism classes of lines with
H¹ of the étale sheaf of units. This identifies the Kummer construction
as well as giving exactness results for it needed in paper 3.

For the descent step we use the torsor dress of the Godement 1-cocycle.
We prove that a units torsor has sections even Zariski locally. For an
affine étale chart V = Spec B over an affine open Spec R, where we have
a section t of the torsor, set p = t₁/t₂ in D = B ⊗ B. Consider the map
K(c) = c₁ p - c₂ from B to D. Now (id ⊗ K)(p) = p₁₂ p₂₃ - p₁₃ = 0.
By flatness, p is a sum of tensors b ⊗ c with K(c)=0. So we can arrange
c with K(c)=0 and non-vanishing at a given point of V. Now tc is a section
of the torsor on V[c⁻¹] invariant under descent, so a section even over
a Zariski open.

We then do low-degree cochain arguments to bridge to `frameEt`.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Hilbert90
open KummerRoot

variable {X : Scheme.{0}}

namespace Aff
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C]
    (u : Sp R ⟶ X) [IsOpenImmersion u]

theorem affineEt :
    Etale (Sp.map (algebraMap R B)) ↔ Algebra.Etale R B :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap

variable [Algebra.Etale R B] [Algebra.Etale R C]

local instance affineEta : Etale (Sp.map (algebraMap R B)) := affineEt.mpr inferInstance

local instance affineTensor : Algebra.Etale R (B ⊗[R] C) :=
  Algebra.Etale.comp R B _

variable (B) in
abbrev V : X.EtChart :=
  .of (Sp.map (algebraMap R B) ≫ u)

def arr (f : B →ₐ[R] C) : V C u ⟶ V B u :=
  ⟨Sp.map f.toRingHom, (Category.assoc _ _ _).symm.trans (by
    rw [← Sp.map_comp, show f.toRingHom.comp (algebraMap R B) = algebraMap R C from
      RingHom.ext (f.commutes)])⟩

variable {u} {x : X.GeomPt}

variable (B u x) in
abbrev Lift := x.Lift (V B u).hom

def restrict (f : B →ₐ[R] C) (t : Lift C u x) : Lift B u x :=
  t.res (arr u f)

def ev (t : Lift B u x) : B →+* x.O := t.germ.comp Sp.global.toRingHom

theorem eval (f : B →ₐ[R] C) (t : Lift C u x) (r) :
    ev t (f r) = ev (restrict f t) r := by
  change t.germ (Sp.global (f.toRingHom r)) = _
  rw [← Sp.appTop_map_global]
  exact (t.germ_res (arr u f) _).symm

variable (u) in
theorem ev_ext {a b : B} (h : ∀ x (t : Lift B u x), ev t a = ev t b) : a = b :=
  Sp.global.injective (OverPoint.Lift.germ_ext (V B u).hom h)

open Algebra.TensorProduct (includeLeft includeRight)

theorem pair (t : Lift B u x) (s : Lift C u x) :
    ∃ l : Lift (B ⊗[R] C) u x, restrict (includeLeft (S := R)) l = t ∧ restrict includeRight l = s := by
  have e : t.hom ≫ Sp.map (algebraMap R B) = s.hom ≫ Sp.map (algebraMap R C) := by
    rw [← cancel_mono u, Category.assoc, Category.assoc]
    exact t.fac.trans s.fac.symm
  obtain ⟨l,ht,hs⟩ := (Sp.pb_tensor R B C).exists_lift _ _ e
  refine ⟨⟨l,?_⟩,OverPoint.Lift.ext ht, OverPoint.Lift.ext hs⟩
  change l ≫ Sp.map (algebraMap R (B ⊗[R] C)) ≫ u = _
  rw [IsScalarTower.algebraMap_eq R B _, Sp.map_comp, Category.assoc, ← Category.assoc, ht]
  exact t.fac

/-! The descent algebra given a discontinuous trivialization `τ` over V
with regular transition `p`. -/

local notation "D" => B ⊗[R] B
local notation "L" => (includeLeft (S := R))
local notation "F" => (includeRight (R := R))

def K (p : D) : B →ₗ[R] D where
  toFun b := L b * p - F b
  map_add' b c := by rw [map_add,map_add,add_mul,add_sub_add_comm]
  map_smul' r b := by
    rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, smul_mul_assoc,
      RingHom.id_apply, smul_sub]

theorem ev_tensor (t : Lift (B ⊗[R] C) u x) (b : B) (c : C) :
    ev t (b ⊗ₜ[R] c) = ev (restrict L t) b * ev (restrict F t) c := by
  rw [← eval, ← eval, ← map_mul]
  simp

theorem ev_K (t : Lift (D) u x) (p : D) (b) :
    ev t (K p b) = ev (restrict L t) b * ev t p - ev (restrict F t) b := by
  rw [← eval, ← eval, ← map_mul, ← map_sub]; rfl

attribute [local irreducible] ev restrict

theorem ev_ker (p : D) (t : Lift (B ⊗[R] (D)) u x) (l r : Lift (D) u x)
    (hl : restrict L l = restrict L t) (hr : restrict L r = restrict L t)
    (hl' : restrict F l = restrict L (restrict F t))
    (hr' : restrict F r = restrict F (restrict F t)) (q : D) :
    ev t ((K p).lTensor B q) = ev l q * ev (restrict F t) p - ev r q := by
  induction q with
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,map_add,add_mul,add_sub_add_comm]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, ev_tensor, ev_K, ev_tensor l a b, ev_tensor r a b,
      hl,hr,hl',hr',mul_sub,mul_assoc]

variable (τ : ∀ x, Lift B u x → x.Oˣ) (p : B ⊗[R] B)

def Transition : Prop :=
  ∀ x (l : Lift (D) u x), ev l p * ↑(τ x (restrict F l)) = τ x (restrict L l)

theorem relation (h : Transition τ p) : (K p).lTensor B p = 0 := by
  refine ev_ext u (fun x t => ?_)
  obtain ⟨l,hl,hl'⟩ := pair (restrict L t) (restrict L (restrict F t))
  obtain ⟨r,hr,hr'⟩ := pair (restrict L t) (restrict F (restrict F t))
  rw [ev_ker p t l r hl hr hl' hr', map_zero, sub_eq_zero]
  refine (τ x (restrict F r)).isUnit.mul_left_inj.mp ?_
  rw [h x r, hr', mul_assoc, h x (restrict F t), ← hl', h x l, hl,hr]

theorem solve (h : Transition τ p) (x) (t : Lift B u x) :
    ∃ b, IsUnit (ev t b) ∧
      ∀ y (v w : Lift B u y), ev v b * ↑(τ y v) = ev w b * ↑(τ y w) := by
  suffices ∃ b, K p b = 0 ∧ IsUnit (ev t b) by
    obtain ⟨b,hb,hu⟩ := this
    refine ⟨b,hu,fun y v w => ?_⟩
    obtain ⟨l,rfl,rfl⟩ := pair v w
    have e := ev_K l p b
    rw [hb,map_zero,eq_comm,sub_eq_zero] at e
    rw [← h y l, ← mul_assoc, e]
  obtain ⟨l,hl,hr⟩ := pair t t
  have h1 : ev l p = 1 := (τ x (restrict F l)).isUnit.mul_left_inj.mp
    (by rw [h x l, one_mul, hl,hr])
  by_contra! h0
  have hall (q : B ⊗[R] LinearMap.ker (K p)) :
      ev l ((LinearMap.ker (K p)).subtype.lTensor B q) ∈ IsLocalRing.maximalIdeal x.O := by
    induction q with
    | add _ _ ha hb => rw [map_add,map_add]; exact add_mem ha hb
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, ev_tensor, hr]
      exact Ideal.mul_mem_left _ _ (h0 b b.property)
  obtain ⟨q,hq⟩ := (Module.Flat.lTensor_exact B (K p).exact_subtype_ker_map p).mp
    (relation τ p h)
  specialize hall q
  rw [hq,h1] at hall
  exact hall isUnit_one

end Aff

/-! ## Local splitting of a cocycle -/

open Filter Topology

abbrev near (x : X) : Filter X.GeomPt := comap OverPoint.center (𝓝 x)

abbrev T (k : (UnitsSh X).D1) (hk : (UnitsSh X).δ1 k = 0) := (UnitsSh X).torsor k hk

abbrev mulVal {x : X.GeomPt} (a : (UnitsSh X).stalk x) : x.Oˣ :=
  Additive.toMul a

def Primitive (k : (UnitsSh X).D1) (s : (UnitsSh X).D0) (x : X) : Prop :=
  ∀ᶠ y in near x, (UnitsSh X).δ0 s y = k y

variable {k : (UnitsSh X).D1} (hk : (UnitsSh X).δ1 k = 0)

theorem ratioMap :
    (T k hk).Map₂ (T k hk) (UnitsSh X).sheets (fun _ => (· - ·)) := by
  rw [Sheets.map₂_iff_coact]
  intro x a b
  rw [AbSh.coact_torsor, AbSh.coact_torsor, Sheets.coact_sub]
  exact (add_sub_add_right_eq_sub ..).symm

/-- A section with values independent of lifts gives a primitive. -/
theorem primitive_of_equal {x : X.GeomPt} {U : X.EtChart}
    (t : x.Lift U.hom) {f} (hf : (T k hk).Good (U := U) f)
    (h : ∀ y v w, f y v = f y w) :
    ∃ s, Primitive k s x.center := by
  have hex (y : X.GeomPt) : ∃ a, ∀ v, f y v = a := by
    by_cases hy : Nonempty (y.Lift U.hom)
    · exact ⟨_, fun v => h y v hy.some⟩
    · exact ⟨0, fun v => False.elim (hy ⟨v⟩)⟩
  choose s hs using hex
  refine ⟨s,?_⟩
  rw [Primitive, near, ← OverPoint.ball_eq]
  refine ⟨U,t,fun y v => ?_⟩
  change (UnitsSh X).δ0 s y = k y
  have e := (T k hk).coact_good (hf.congr (t := fun y _ => s y) hs) v
  rw [AbSh.coact_torsor] at e
  rw [AbSh.δ0_apply, sub_eq_iff_eq_add', Site.G.global_eq_germ _ v]
  exact e.symm

theorem primitive_of_correction {x : X.GeomPt} {U : X.EtChart}
    (t : x.Lift U.hom) {f} (hf : (T k hk).Good (U := U) f)
    {g} (hg : (EtO X).sheets.Good (U := U) g)
    (hu : IsUnit (g x t))
    (h : ∀ y v w, g y v * (mulVal (f y v)).val = g y w * (mulVal (f y w)).val) :
    ∃ s, Primitive k s x.center := by
  obtain ⟨V,t,i,rfl,a,ha,e⟩ := (UnitsSh X).sheets.exists_good_over t (Additive.ofMul hu.unit)
  obtain ⟨W,t',j,_,he⟩ := (EtO X).sheets.local_eq
    (show (EtO X).sheets.Good (U := V) (fun y v => (mulVal (a y v)).val) from ha)
    (hg.res i) t (by rw [e]; rfl)
  apply primitive_of_equal hk t'
    (((UnitsSh X).torsor_action k hk ha (hf.res i)).res j)
  intro y v w
  apply Additive.toMul.injective
  apply Units.ext
  let l := (EtSite X).map j y
  let m := (EtSite X).map i y
  change (mulVal (a y (l v))).val * (mulVal (f y (m (l v)))).val =
    (mulVal (a y (l w))).val * (mulVal (f y (m (l w)))).val
  rw [he y v, he y w]
  exact h ..

namespace Aff
attribute [local instance] affineEta affineTensor

open Algebra.TensorProduct (includeLeft includeRight)

theorem primitive_of_affine {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Etale R B]
    (u : Sp R ⟶ X) [IsOpenImmersion u]
    {x : X.GeomPt} (t : Lift B u x) {f} (hf : (T k hk).Good (U := V B u) f) :
    ∃ s, Primitive k s x.center := by
  let L : B →ₐ[R] B ⊗[R] B := includeLeft
  let R' : B →ₐ[R] B ⊗[R] B := includeRight
  obtain ⟨a,ha⟩ := ratioMap hk (hf.res (arr u L)) (hf.res (arr u R'))
  obtain ⟨p,rfl⟩ := Sp.global.surjective a
  let τ (y) (v : Lift B u y) := mulVal (f y v)
  have hp : Transition τ p := by
    intro y l
    have e : ev l p = (τ y (restrict L l) / τ y (restrict R' l)).val := (ha y l).symm
    rw [e]
    exact congrArg Units.val (div_mul_cancel _ _)
  obtain ⟨b,hb,e⟩ := solve τ p hp x t
  exact primitive_of_correction hk t hf
    (show (EtO X).sheets.Good (U := V B u) (fun _ l => ev l b) from
      EtO.germ_good (V B u) (Sp.global b)) hb e

end Aff

include hk in
theorem primitive_exists (a : X) : ∃ s, Primitive k s a := by
  obtain ⟨x,rfl⟩ := OverPoint.center_surjective a
  obtain ⟨(U : X.EtChart), (t : x.Lift U.hom), _, hf, _⟩ :=
    (T k hk).exists_good (p := x) 0
  obtain ⟨R,u,_,ht,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show U.hom t.up.center ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨B,v,_,hv,hv'⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show t.up.center ∈ U.hom ⁻¹ᵁ u.opensRange from ht)
  have hr : Set.range (v ≫ U.hom) ⊆ Set.range u := by
    rintro _ ⟨b,rfl⟩
    exact hv' ⟨_,rfl⟩
  obtain ⟨φ,eφ⟩ := Spec.map_surjective (IsOpenImmersion.lift u _ hr)
  let := φ.hom.toAlgebra
  have e : Sp.map (algebraMap R B) ≫ u = v ≫ U.hom := by
    change Spec.map φ ≫ _ = _
    rw [eφ, IsOpenImmersion.lift_fac]
  have : Etale (Sp.map (algebraMap R B) ≫ u) := by rw [e]; infer_instance
  have : Algebra.Etale R B := Aff.affineEt.mp (Etale.of_comp _ u)
  let i : Aff.V B u ⟶ U := ⟨v, e.symm⟩
  obtain ⟨t',_⟩ := (OverPoint.exists_res_iff t i).mpr hv
  exact Aff.primitive_of_affine hk u t' (hf.res i)

/-! ## Changing sites

The change on Godement cochains is injective. In degree
one we get an isomorphism on cohomology by local lifting
and a diagonal trick.
-/

open Site

theorem germ_et {B : (EtSite X).pt → Type*}
    (s t : ∀ x, B x) (x : X.GeomPt) :
    G.global s x = G.global t x ↔ ∀ᶠ y in near x.center, s y = t y := by
  rw [near, ← OverPoint.ball_eq]
  constructor
  · obtain ⟨U,w,_⟩ := show ∀ᶠ _ in (EtSite X).ball x, True from eventually_true _
    rw [G.global_eq_germ s w, G.global_eq_germ t w, G.germ_eq]
    rintro ⟨V,v,_,_,h⟩
    exact ⟨V,v,h⟩
  · rintro ⟨U,u,h⟩
    rw [G.global_eq_germ s u, G.global_eq_germ t u]
    exact G.germ_congr h

theorem zar_inj {A : (TopSite X).pt → Type*} [∀ x, Nonempty (A x)]
    {B : (EtSite X).pt → Type*} (m : ∀ x, A (EtSite.zar X x) → B x)
    (hm : ∀ x, Function.Injective (m x)) (x : X.GeomPt) :
    Function.Injective ((EtSite.zar X).gOver (p := x) m) := by
  intro a b
  obtain ⟨s,rfl⟩ := exists_global _ a
  obtain ⟨t,rfl⟩ := exists_global _ b
  rw [Geom.gOver_global, Geom.gOver_global, germ_et, near, eventually_comap,
    global_eq_global]
  intro h
  refine h.mono ?_
  intro y hy
  obtain ⟨z,rfl⟩ := OverPoint.center_surjective y
  exact hm z (hy _ rfl)

local notation "A" => X.𝒪.unitsAb
local notation "B" => UnitsSh X
local notation "ζ" => zarUnits X

theorem app_inj (x : X.GeomPt) : Function.Injective ((ζ).app x) := by
  intro a b h
  exact Additive.toMul.injective (Units.ext (x.ofOs_injective
    (congrArg (fun r => (mulVal r).val) h)))

theorem sky_inj (x : X.GeomPt) : Function.Injective ((ζ).sky.app x) :=
  zar_inj _ app_inj x

theorem d1_inj : Function.Injective (ζ).d1 := by
  intro s t h
  funext p
  obtain ⟨x,rfl⟩ := OverPoint.center_surjective p
  exact sky_inj x (congrFun h x)

theorem d2_inj : Function.Injective (ζ).d2 := by
  intro s t h
  funext p
  obtain ⟨x,rfl⟩ := OverPoint.center_surjective p
  exact zar_inj _ sky_inj x (congrFun h x)

theorem primitive_self {s} (x : X.GeomPt) (h : Primitive k s x.center) :
    (B).δ0 s x = k x :=
  (eventually_comap.mp h).self_of_nhds x rfl

theorem primitive_eventually {s a} (h : Primitive k s a) :
    ∀ᶠ b in 𝓝 a, Primitive k s b := by
  simp only [Primitive,near,eventually_comap] at h ⊢
  exact eventually_eventually_nhds.mpr h

def Descends (a : X) (s : (B).D0) : Prop :=
  ∃ r : (A).D0, ∀ x : X.GeomPt, x.center = a → (ζ).d0 r x = s x

theorem desc_diff {a : X} {s t : (B).D0}
    (hs : Primitive k s a) (ht : Primitive k t a) :
    Descends a (s-t) := by
  have h : ∀ᶠ x in near a, (B).δ0 (s-t) x = 0 :=
    (hs.and ht).mono fun x hx => by
      rw [map_sub,Pi.sub_apply,hx.1,hx.2,sub_self]
  obtain ⟨W,hW,ha⟩ : ∃ W : X.Opens,
      (∀ x : X.GeomPt, x.center ∈ W → (B).δ0 (s-t) x = 0) ∧ a ∈ W := by
    obtain ⟨W,hW,hWo,ha⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
    exact ⟨⟨W,hWo⟩, fun x hx => hW hx x rfl, ha⟩
  have hg : (B).sheets.Good (U := Scheme.EtChart.of W.ι) (fun x _ => (s-t) x) := by
    rw [Sheets.good_iff_coact]
    intro x v
    have he := hW x v.mem
    rw [AbSh.δ0_apply, sub_eq_zero, Site.G.global_eq_germ _ v] at he
    exact he.symm
  obtain ⟨q,hq⟩ := hg
  obtain ⟨q,rfl⟩ := (ConcreteCategory.bijective_of_isIso W.topIso.inv).surjective q
  let r := X.rawOf W q
  have he (x : X.GeomPt) (h : x.center ∈ W) :
      x.ofOs (r x.center) = mulVal ((s-t) x) := by
    obtain ⟨v⟩ := (x.nonempty_lift_open W).mpr h
    unfold r
    rw [X.rawOf_apply _ h, ← v.germ_topIso]
    exact (hq x v).symm
  have hu : IsUnit (r a) := by
    obtain ⟨x,rfl⟩ := OverPoint.center_surjective a
    rw [← isUnit_map_iff x.ofOs, he x ha]
    exact Units.isUnit _
  classical
  refine ⟨Pi.single a (Additive.ofMul hu.unit), ?_⟩
  rintro x rfl
  change (ζ).app x ((Pi.single x.center _ : (A).D0) x.center) = _
  erw [Pi.single_eq_same]
  exact Additive.toMul.injective (Units.ext (he x ha))

theorem reflects_boundary (w : (A).D1) (hw : (A).δ1 w = 0)
    (s : (B).D0) (hs : (B).δ0 s = (ζ).d1 w) :
    ∃ t, (A).δ0 t = w := by
  have hd (a : X) : Descends a s := by
    obtain ⟨t,ht⟩ := (δ1_eq_zero (A)).mp (congrFun hw a)
    have hp : Primitive ((ζ).d1 w) ((ζ).d0 t) a :=
      ((tendsto_comap : Tendsto OverPoint.center (near a) (𝓝 a)).eventually ht).mono
        (fun x hx => by
          rw [AbSh.Arrow.δ0_d0]
          exact congrArg ((ζ).sky.app x) hx)
    obtain ⟨r,hr⟩ := desc_diff (s := s) (.of_forall (congrFun hs)) hp
    refine ⟨r+t,fun x hx => ?_⟩
    rw [map_add, Pi.add_apply, hr x hx, Pi.sub_apply, sub_add_cancel]
  choose t ht using hd
  let r : (A).D0 := fun a => t a a
  have e : (ζ).d0 r = s := funext fun x => ht _ x rfl
  exact ⟨r, d1_inj (by rw [← AbSh.Arrow.δ0_d0, e, hs])⟩

theorem δ0_congr_et (x : X.GeomPt) {s t : (B).D0}
    (h : ∀ᶠ y in near x.center, s y = t y) :
    (B).δ0 s x = (B).δ0 t x := by
  rw [AbSh.δ0_apply, AbSh.δ0_apply, (germ_et _ _ _).mpr h,
    (eventually_comap.mp h).self_of_nhds x rfl]

include hk in
theorem lifts_cocycle :
    ∃ (w : (A).D1) (t : (B).D0), (A).δ1 w = 0 ∧ (ζ).d1 w = k - (B).δ0 t := by
  classical
  choose s hs using primitive_exists hk
  let t : (B).D0 := fun x => s x.center x
  have hd (a b) (h : Primitive k (s a) b) : Descends b (s a - s b) :=
    desc_diff h (hs b)
  choose! r hr using hd
  let v (a : X) : (A).D0 := fun b => r a b b
  have hv (a : X) : ∀ᶠ y in near a, (ζ).d0 (v a) y = (s a - t) y :=
    ((tendsto_comap : Tendsto OverPoint.center (near a) (𝓝 a)).eventually
      (primitive_eventually (hs a))).mono fun y h => hr a _ h y rfl
  let w : (A).D1 := fun a => (A).δ0 (v a) a
  have hw : (ζ).d1 w = k - (B).δ0 t := by
    funext (x : X.GeomPt)
    change (ζ).d1 ((A).δ0 (v x.center)) x = _
    rw [← AbSh.Arrow.δ0_d0, δ0_congr_et x (hv x.center), map_sub, Pi.sub_apply,
      primitive_self x (hs x.center)]
    rfl
  refine ⟨w,t,d2_inj ?_,hw⟩
  rw [← AbSh.Arrow.δ1_d1, hw, map_sub, hk, AbSh.δ1_δ0, sub_self, map_zero]

theorem bijective : Function.Bijective ((zarUnits X).H 1) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨w,hw,rfl⟩ := AbSh.clLow_surj x
    have hm : (B).δ1 ((ζ).d1 w) = 0 := by rw [AbSh.Arrow.δ1_d1, hw,map_zero]
    rw [AbSh.Arrow.H_clLow _ hw, AbSh.clLow_eq_zero hm, AbSh.clLow_eq_zero hw]
    rintro ⟨s,hs⟩
    exact reflects_boundary w hw s hs
  · intro x
    obtain ⟨c,hc,rfl⟩ := AbSh.clLow_surj x
    obtain ⟨w,t,hw,e⟩ := lifts_cocycle hc
    have hm : (B).δ1 ((ζ).d1 w) = 0 := by rw [AbSh.Arrow.δ1_d1, hw,map_zero]
    have ht := (B).δ1_δ0 t
    refine ⟨(A).clLow w, ?_⟩
    rw [AbSh.Arrow.H_clLow _ hw, ← sub_add_cancel c ((B).δ0 t), ← e, AbSh.clLow_add hm ht,
      (AbSh.clLow_eq_zero ht).mpr ⟨_,rfl⟩, add_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Hilbert90

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open KummerRoot

variable {X : Scheme.{0}}

theorem frameEt_eq_iff {L M : X.Line} : frameEt L = frameEt M ↔ L.Isomorphic M :=
  Hilbert90.bijective.injective.eq_iff.trans frameClass_eq_iff

theorem frameEt_surj (c : (UnitsSh X).H 1) : ∃ L : X.Line, frameEt L = c :=
  Hilbert90.bijective.surjective.comp frameClass_surj c

theorem frameEt_one : frameEt (1 : X.Line) = 0 :=
  add_eq_left.mp ((frameEt_mul (1 : X.Line) 1).symm.trans (by rw [one_mul]))

theorem frameEt_pow (L : X.Line) (n : ℕ) : frameEt (L ^ n) = n • frameEt L := by
  induction n with
  | zero => rw [pow_zero,frameEt_one,zero_smul]
  | succ n ih => rw [pow_succ,frameEt_mul,ih,succ_nsmul]

theorem H_times {S : Site} (A : AbSh S) (n : ℕ) (i : ℤ) (x) :
    (n • AbSh.Hom.id A).H i x = n • x := by
  induction n with
  | zero => rw [zero_smul, zero_smul, AbSh.Hom.zero_H]; rfl
  | succ n ih => rw [succ_nsmul, AbSh.Hom.add_H, AddMonoidHom.add_apply, ih, succ_nsmul, AbSh.Hom.id_H]; rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace OAI.NumberTheory.Transcendence.KummerRoot
open PeriodRelations.Picard

variable {X : Scheme.{0}} {n : ℕ}

theorem c1_zero_iff (z : On n X) (L : X.Line) :
    z.c1 L = 0 ↔ ∃ M : X.Line, (M ^ n).Isomorphic L := by
  rw [c1, neg_eq_zero, AddEquiv.map_eq_zero_iff, z.ses.les.right]
  change (∃ y, (powSh X n).H 1 y = _) ↔ _
  rw [(show Function.Surjective (fun M : X.Line => frameEt M) from frameEt_surj).exists]
  simp_rw [powSh, H_times, ← frameEt_pow, frameEt_eq_iff]

end OAI.NumberTheory.Transcendence.KummerRoot

/-! ## Consequence: saturation and division of c₁

Over any alg closed k with complex embedding, if c₁(L) = n y, L has
an n-th root with c₁ y. We will use this both to prove saturation
and for divisibility of the kernel.

Proof. Modulo n, the class of L is zero, so by Artin and Kummer
we find some root. To adjust it, we need an n-torsion line bundle
with given n-torsion c₁. But n-torsion classes are Bocksteins of
H¹ classes, which define n-torsion line bundles by Artin and
Kummer; we can relate these two boundaries on the holomorphic side.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace EtArch
open Analytic KummerRoot

variable [EtaleAnFacts] {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)

omit [EtaleAnFacts] in
theorem bock_seq (P : Site) (n : ℕ) [NeZero n] :
    AbSh.ShortExact (n • AbSh.Hom.id (Constant.sheaf P ℤ)) (AbSh.Hom.const P (cast n)) where
  inj _ _ _ h := by
    apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n)
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    exact h
  exact _ x := by
    change (↑(show ℤ from x) : ZMod n) = 0 ↔ ∃ y : ℤ, n • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_def]
    exact exists_congr fun _ => by rw [nsmul_eq_mul, eq_comm]
  surj _ := ZMod.ringHom_surjective (Int.castRingHom (ZMod n))

variable {n : ℕ} [NeZero n]
local notation "P" => TopSite (X.pt s)
local notation "A" => HolSheaf (X.pt s)

theorem bock_root {z : On n X.X} (h : Normal X s z) (x) :
    (expExact A).conn Support.d12 ((rootHom X s z).H 1 x) =
      (bock_seq P n).conn Support.d12 x := by
  rw [ (bock_seq P n).conn_natural (expExact A) (.id _)
    ((divide X s n).comp (intHom A)) (rootHom X s z), AbSh.Hom.id_H, AddMonoidHom.id_apply ]
  · refine AbSh.Hom.ext (funext fun x => DFunLike.ext _ _ fun m => ?_)
    let f : ℤ →+ HolOs x := ((divide X s n).comp (intHom A)).app x
    exact ((map_nsmul f _ m).trans (n_divide X s x _)).symm
  · rw [root_cast X s h]; rfl

omit [NeZero n] in
theorem root_compare (z : On n X.X) (x) :
    (rootHom X s z).H 1 ((compare X s (ZMod n)).H 1 x) =
      (unitsArr (map X s)).H 1 (z.expSh.H 1 x) := by
  rw [← AbSh.Hom.arrow_H, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, compare,
    root_et, AbSh.Arrow.comp_H, AbSh.Hom.arrow_H]
  rfl

end EtArch

open KummerRoot Betti
variable {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ)
  (n : ℕ) [NeZero n]

theorem exists_standard_root :
    ∃ z : KummerRoot n k, s.toRingHom z.ζ = Complex.exp (2 * Real.pi * Complex.I / n) := by
  let z := KummerRoot.ofField (Complex.isPrimitiveRoot_exp n (NeZero.ne n))
    (by exact_mod_cast NeZero.ne n)
  obtain ⟨t,h⟩ := KummerRoot.exists_of_map s.toRingHom z
  exact ⟨t, congrArg KummerRoot.ζ h⟩

variable [EtaleAnFacts] [ZigComparison] [ArtinComparison] [AnRegular]

theorem surj_compare (i) : Function.Surjective ((EtArch.compare X s (ZMod n)).H i) := by
  intro x
  obtain ⟨y,hy⟩ := (Arch.bijective_EB X s n i).surjective (abBet _ _ _ x)
  obtain ⟨y,rfl⟩ := (Constant.switch (EtSite X.X) (ZMod n) i).surjective y
  rw [EtArch.EB_switch] at hy
  exact ⟨y,(abBet_bijective _ _ (AnRegular.regular X s)).injective hy⟩

theorem c1_torsion (x : cohom ℤ (X.pt s) 2) (h : n • x = 0) :
    ∃ L : X.X.Line, (L ^ n).Isomorphic 1 ∧ X.c1 s L = x := by
  obtain ⟨z₀,hz₀⟩ := exists_standard_root s n
  let z := z₀.sp.pull X.π
  have hz : EtArch.Normal X s z := z₀.normal_standard X s hz₀
  have e := abBet_bijective ℤ 2 (AnRegular.regular X s)
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨b,hb⟩ := ((EtArch.bock_seq _ n).les.left Support.d12 (-x)).mp (by
    rw [H_times]; apply e.injective; rw [map_nsmul, map_neg, smul_neg, h, map_zero, neg_zero])
  obtain ⟨c,rfl⟩ := surj_compare X s n 1 b
  obtain ⟨L,hL⟩ := frameEt_surj (z.expSh.H 1 c)
  refine ⟨L,?_,?_⟩
  · rw [← frameEt_eq_iff, frameEt_pow, frameEt_one, ← H_times]
    exact (z.ses.les.mid _ _).mpr ⟨c,hL.symm⟩
  · rw [← EtArch.bock_root X s hz, EtArch.root_compare, ← hL, EtArch.units_frame] at hb
    rw [SFT.c1, c1Hol_eq_abBet, c1Ab, hb, neg_neg]

theorem c1_division [ChernLaws] (L : X.X.Line) (x : cohom ℤ (X.pt s) 2)
    (h : X.c1 s L = n • x) :
    ∃ M : X.X.Line, (M ^ n).Isomorphic L ∧ X.c1 s M = x := by
  obtain ⟨z,hz⟩ := exists_standard_root s n
  have h0 : (z.sp.pull X.π).c1 L = 0 := by
    apply (Arch.bijective_EB X s n 2).injective
    rw [z.EB_c1 X s hz, h, map_nsmul, map_zero,
      ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  obtain ⟨M,hM⟩ := (c1_zero_iff _ _).mp h0
  have h' : n • (x - X.c1 s M) = 0 := by
    rw [smul_sub, ← X.c1_pow, X.c1_eq s hM, h, sub_self]
  obtain ⟨N,hN,e⟩ := c1_torsion _ _ _ _ h'
  refine ⟨N * M, ?_, by rw [X.c1_mul, e, sub_add_cancel]⟩
  rw [mul_pow]
  simpa only [one_mul] using hN.mul hM

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
