module

public import OAI.NumberTheory.Transcendence.Deep.Et.SchPair
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ClosedSupport
public import OAI.NumberTheory.Transcendence.Deep.Et.TuftGlobal
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint

/-!
# The pair sequence

Comparison to the cohomology of the boundary (with reduced structure) and
connecting homomorphism `δ` in degree 1 from locally constant functions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

open CxSh

universe u

/-- A complex supported on a closed subscheme computes its cohomology there. -/
public lemma CxSh.Arrow.rg_qiso_of_closed_support [EtIntegralBC.{u}]
    {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]
    {A : CxSh (EtSite X)} {B : CxSh.{_, u} (EtSite Y)}
    (a : A.Arrow B) (e : a.base = EtSite.map i)
    (hb : B.BoundedBelow) (ha : a.Qiso)
    (hout : ∀ p : X.GeomPt, p.center ∉ Set.range i → ∀ n, Subsingleton ((A.stalk p).H n)) :
    a.rg.Qiso := by
  let f := EtSite.map i
  let b := f.adjoint a e
  have hb' : b.Qiso := by
    intro p
    by_cases hp : p.center ∈ Set.range i
    · obtain ⟨q, rfl⟩ : ∃ q : Y.GeomPt, q.push i = p := by
        obtain ⟨g, hg⟩ := IsClosedImmersion.exists_lift_of_reduced p.hom i
          (by rintro _ ⟨x, rfl⟩; simpa)
        exact ⟨_, (⟨g, hg⟩ : p.Lift i).push_up⟩
      have h : ((f.counitCx B).comp b.arrow).Qiso := by
        rw [Geom.counit_adjoint]
        exact ha
      exact (Cx.Hom.qiso_of_bijective _ (EtIntegralBC.counit i B q)).cancel_left (h q)
    have hOut := hout p hp
    have hOut' := EtIntegralBC.outside i B hp
    intro n
    refine ⟨fun _ _ _ => Subsingleton.elim .., fun x => ⟨0, ?_⟩⟩
    obtain ⟨y, -, rfl⟩ := Cx.cl_surj x
    rw [show y = 0 from (hOut' n).elim ..]
    simp
  rw [← f.counit_adjoint a e, Arrow.rg_comp, Hom.rg_arrow]
  exact (f.counit_rg_qiso_of_pushToR hb (EtIntegralBC.pushToR i hb)).comp hb'.rg

namespace Et

section LC

variable {X Y : Scheme.{0}}
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]

public lemma post_lcEquiv (a : A →+ B) (z : LocallyConstant X A) :
    (post X a).H 0 (lcEquiv X A z) = lcEquiv X B (z.map a) := by
  obtain ⟨w, hw⟩ := (lcEquiv X B).surjective ((post X a).H 0 (lcEquiv X A z))
  suffices w = z.map a by rw [← hw, this]
  apply LocallyConstant.ext
  intro x
  obtain ⟨p, rfl⟩ := OverPoint.center_surjective x
  have h := congrArg ((pull B p.hom).H 0) hw
  rw [pull_lcEquiv, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← post_pull, Cx.Hom.comp_H, AddMonoidHom.comp_apply, pull_lcEquiv,
    show z.comap ⟨p.hom, p.hom.continuous⟩ = .const _ (z p.center) from
      LocallyConstant.ext fun t => congrArg z (p.hom_apply t),
    lcEquiv_const, post_constClass, ← lcEquiv_const] at h
  exact DFunLike.congr_fun ((lcEquiv _ _).injective h) default

public lemma lcEquiv_smul {R : Type*} [Ring R] [Module R A]
    (r : R) (z : LocallyConstant X A) :
    lcEquiv X A (r • z) = r • lcEquiv X A z := by
  have h := post_lcEquiv (DistribSMul.toAddMonoidHom A r) z
  rw [post_smul, Cx.smulMap_H_apply] at h
  exact h.symm

public lemma pullH_lcEquiv {R : Type*} [Ring R] (f : X ⟶ Y) (z : LocallyConstant Y R) :
    pullH R f 0 (lcEquiv Y R z) = lcEquiv X R (z.comap ⟨f, f.continuous⟩) :=
  pull_lcEquiv ..

end LC

namespace SchPair

open Scheme.IdealSheafData

@[expose] public section

variable (P : SchPair)

abbrev B : Scheme := (vanishingIdeal ⟨P.boundary, P.closed⟩).subscheme

abbrev inc : P.B ⟶ P.X := (vanishingIdeal ⟨P.boundary, P.closed⟩).subschemeι

lemma range_inc : Set.range P.inc = P.boundary := by
  unfold inc
  rw [range_subschemeι, coe_support_vanishingIdeal]
  rfl

lemma inc_mem (x : P.B) : P.inc x ∈ P.boundary :=
  P.range_inc ▸ Set.mem_range_self _

def boundHomeo : P.B ≃ₜ P.boundary :=
  P.inc.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr P.range_inc)

@[simp] lemma boundHomeo_val (x : P.B) : (P.boundHomeo x).val = P.inc x := rfl

variable {P} {Q : SchPair}

def Hom.boundMap (f : P.Hom Q) : C(P.boundary, Q.boundary) :=
  ⟨Set.MapsTo.restrict _ _ _ f.boundary, f.map.continuous.restrict _⟩

@[simp] lemma Hom.boundMap_val (f : P.Hom Q) (x : P.boundary) :
    (f.boundMap x).val = f.map x := rfl

lemma Hom.bound_exists (f : P.Hom Q) : ∃ g : P.B ⟶ Q.B, g ≫ Q.inc = P.inc ≫ f.map :=
  IsClosedImmersion.exists_lift_of_reduced _ _ (by
    rw [Q.range_inc]
    rintro _ ⟨x, rfl⟩
    exact f.boundary (P.inc_mem x))

def Hom.bound (f : P.Hom Q) := f.bound_exists.choose

@[reassoc] lemma Hom.bound_inc (f : P.Hom Q) : f.bound ≫ Q.inc = P.inc ≫ f.map :=
  f.bound_exists.choose_spec

lemma Hom.boundHomeo_bound (f : P.Hom Q) (x : P.B) :
    Q.boundHomeo (f.bound x) = f.boundMap (P.boundHomeo x) :=
  Subtype.ext (congrArg (· x) f.bound_inc)

end

variable (P : SchPair) (R : Type u) [Ring R]

abbrev S := P.bangSub (coeff R P.X)

def toB : (S P R).quot.Arrow (coeff R P.B) :=
  (S P R).descArrow (.const (EtSite.map P.inc) (.id _))
    (fun p _ _ hx => hx (not_not.mpr (P.inc_mem p.center)))

lemma toB_base : (toB P R).base = EtSite.map P.inc := rfl

lemma toB_π : (toB P R).comp (S P R).π.arrow = .const (EtSite.map P.inc) (.id _) :=
  (S P R).descArrow_π ..

lemma toB_linear : (toB P R).Linear R := by
  change (toB P R).Semilinear (RingHom.id R)
  unfold toB
  exact (S P R).semilinear_descArrow (fun _ _ _ _ => rfl) _

lemma toB_isPull : (toB P R).IsPull := by
  intro p i
  let q := p.push P.inc
  have e (x) : ((toB P R).app p).f i (((S P R).π.app q).f i x) = x := rfl
  exact ⟨fun x y h => by
    obtain ⟨x, rfl⟩ := (S P R).π_surjective q i x
    obtain ⟨y, rfl⟩ := (S P R).π_surjective q i y
    exact congrArg _ (show x = y from h), fun x => ⟨_, e x⟩⟩

lemma toB_out {p : P.X.GeomPt} (hp : p.center ∉ Set.range P.inc) (i : ℤ) :
    Subsingleton (((S P R).quot.stalk p).H i) := by
  rw [P.range_inc] at hp
  have : ∀ v : ((S P R).quot.stalk p).E i, v = 0 := by
    intro v
    obtain ⟨x, rfl⟩ := (S P R).π_surjective p i v
    obtain ⟨y, rfl⟩ := P.bang_ι_surjective _ hp i x
    exact congrArg (fun m => (Hom.app m p).f i y) (S P R).π_ι
  constructor
  intro x y
  obtain ⟨x, -, rfl⟩ := Cx.cl_surj x
  obtain ⟨y, -, rfl⟩ := Cx.cl_surj y
  rw [this x, this y]

variable [EtIntegralBC.{u}]

lemma toB_rg_qiso : (toB P R).rg.Qiso :=
  Arrow.rg_qiso_of_closed_support P.inc _ rfl
    ⟨_, coeff_isGE R P.B⟩ (fun p => Cx.Hom.qiso_of_bijective _ (toB_isPull P R p))
    (fun _ => toB_out P R)

/-- The relative boundary. -/
public def boundaryMap {i j : ℤ} (h : i + 1 = j) :
    cohom R P.B i →ₗ[R] P.H R j :=
  ((S P R).shortExact.rg.δLinear ((S P R).linear_ι.rg) ((S P R).linear_π.rg) h).comp
    (LinearEquiv.ofBijective ((toB P R).rg.HLinear (toB_linear P R).rg i)
      (toB_rg_qiso P R i)).symm.toLinearMap

lemma boundary_toB {i j : ℤ} (h : i + 1 = j) (x) :
    P.boundaryMap R h ((toB P R).rg.H i x) = (S P R).shortExact.rg.δ h x :=
  congrArg ((S P R).shortExact.rg.δ h) ((LinearEquiv.ofBijective ((toB P R).rg.HLinear (toB_linear P R).rg i)
    (toB_rg_qiso P R i)).symm_apply_apply x)

omit [EtIntegralBC.{u}] in
lemma toB_rg_π (i : ℤ) (x) :
    (toB P R).rg.H i ((S P R).π.rg.H i x) = pullH R P.inc i x := by
  rw [pullH_apply, pull, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← Hom.rg_arrow, ← Arrow.rg_comp, toB_π]

public lemma exact_π_inc (i : ℤ) : Function.Exact (P.π R i) (pullH R P.inc i) := by
  intro x
  rw [← toB_rg_π, map_eq_zero_iff _ (toB_rg_qiso P R i).1]
  exact (S P R).shortExact.rg.exact_mid i x

public lemma exact_boundary_π {i j : ℤ} (h : i+1=j) :
    Function.Exact (P.boundaryMap R h) (P.π R j) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := ((S P R).shortExact.rg.exact_left h x).mp hx
    exact ⟨_, boundary_toB P R h y⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := (toB_rg_qiso P R i).2 y
    rw [boundary_toB]
    exact ((S P R).shortExact.rg.exact_left h _).mpr ⟨_, rfl⟩

public lemma exact_inc_boundary {i j : ℤ} (h : i+1=j) :
    Function.Exact (pullH R P.inc i) (P.boundaryMap R h) := by
  intro x
  obtain ⟨x, rfl⟩ := (toB_rg_qiso P R i).2 x
  rw [boundary_toB, (S P R).shortExact.rg.exact_right h x]
  exact ⟨by rintro ⟨y, rfl⟩; exact ⟨_, (toB_rg_π P R i y).symm⟩,
    by rintro ⟨y, h⟩; exact ⟨y, (toB_rg_qiso P R i).1 ((toB_rg_π P R i y).trans h)⟩⟩

universe v

variable {P R} {Q : SchPair} {T : Type v} [Ring T]
attribute [local irreducible] Cx.Hom.H

lemma boundary_natural [EtIntegralBC.{v}]
    (f : (coeff R P.X).Arrow (coeff T Q.X))
    (m : f.MapsTo (S P R) (S Q T))
    (g : (coeff R P.B).Arrow (coeff T Q.B))
    (w : g.comp (.const (EtSite.map P.inc) (.id _)) =
      (Arrow.const (EtSite.map Q.inc) (.id _)).comp f)
    {i j : ℤ} (h : i+1=j) (x) :
    Q.boundaryMap T h (g.rg.H i x) = (f.restrict m).rg.H j (P.boundaryMap R h x) := by
  have e : g.comp (toB P R) = (toB Q T).comp (f.mapQuot m) := by
    apply Arrow.cancel_surj _ (S P R).π_surjective
    rw [Arrow.comp_assoc, toB_π, w, Arrow.comp_assoc, Arrow.mapQuot_π, ← Arrow.comp_assoc, toB_π]
  obtain ⟨x, rfl⟩ := (toB_rg_qiso P R i).2 x
  rw [boundary_toB, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Arrow.rg_comp,
    e, Arrow.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, boundary_toB]
  apply (S P R).shortExact.rg.naturality (S Q T).shortExact.rg _ f.rg
  · rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp, Arrow.ι_restrict]
  · rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp, Arrow.mapQuot_π]

variable (R) in
public lemma Hom.pull_boundary (f : P.Hom Q) {i j : ℤ} (h : i+1=j) (x) :
    f.pull R j (Q.boundaryMap R h x) = P.boundaryMap R h (pullH R f.bound i x) := by
  rw [Hom.pull_apply, Hom.arrow, pullH_apply, Et.pull]
  symm
  apply boundary_natural
  refine Arrow.ext ?_ (fun _ => .refl _)
  change (EtSite.map Q.inc).comp (EtSite.map f.bound) =
    (EtSite.map f.map).comp (EtSite.map P.inc)
  rw [← EtSite.map_comp, ← EtSite.map_comp, f.bound_inc]

variable (P)

public lemma post_boundary [EtIntegralBC.{v}]
    (a : R →+ T) {i j : ℤ} (h : i+1=j) (x) :
    P.post a j (P.boundaryMap R h x) =
      P.boundaryMap T h ((Et.post P.B a).H i x) := by
  rw [post, postMap, Et.post, ← Hom.rg_arrow, ← Hom.rg_arrow]
  symm
  exact boundary_natural (coeffPost P.X a).arrow (P.mapsTo_post a) (coeffPost P.B a).arrow
    (CxSh.Arrow.ext ((Geom.comp_id (EtSite.map P.inc)).trans (Geom.id_comp _).symm)
      (fun _ => .refl _)) h x

public section

variable (R)

/-- Degree 1 boundary expressed via locally constant functions. -/
def δ : LocallyConstant P.boundary R →ₗ[R] P.H R 1 :=
  let φ : LocallyConstant P.B R →ₗ[R] cohom R P.B 0 :=
    { lcEquiv P.B R with map_smul' := lcEquiv_smul }
  P.boundaryMap R (show (0:ℤ)+1=1 from rfl) ∘ₗ φ ∘ₗ
    LocallyConstant.comapₗ R P.boundHomeo

lemma δ_def (x) :
    P.δ R x =
      P.boundaryMap R (show (0:ℤ)+1=1 from rfl)
        (lcEquiv P.B R (x.comap P.boundHomeo)) := by rfl

variable {P} in
lemma Hom.pull_δ (f : P.Hom Q) (x) :
    f.pull R 1 (Q.δ R x) = P.δ R (x.comap f.boundMap) := by
  rw [δ_def, δ_def, Hom.pull_boundary R f, pullH_lcEquiv]
  exact congrArg (fun z => P.boundaryMap R _ (lcEquiv P.B R z))
    (LocallyConstant.ext fun y => congrArg x (f.boundHomeo_bound y))

variable {R} in
lemma post_δ [EtIntegralBC.{v}] (a : R →+ T) (x) :
    P.post a 1 (P.δ R x) = P.δ T (x.map a) := by
  rw [δ_def, δ_def, post_boundary, post_lcEquiv]; rfl

lemma δ_eq_zero (x) :
    P.δ R x = 0 ↔ ∃ z : LocallyConstant P.X R, ∀ p : P.boundary, z p = x p := by
  rw [δ_def, exact_inc_boundary]
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨z, rfl⟩ := (lcEquiv P.X R).surjective y
    rw [pullH_lcEquiv] at h
    refine ⟨z, fun p => ?_⟩
    obtain ⟨p, rfl⟩ := P.boundHomeo.surjective p
    exact DFunLike.congr_fun ((lcEquiv P.B R).injective h) p
  · rintro ⟨z, h⟩
    refine ⟨lcEquiv P.X R z, ?_⟩
    rw [pullH_lcEquiv]
    exact congrArg _ (LocallyConstant.ext fun p => h (P.boundHomeo p))

lemma exact_δ_π : Function.Exact (P.δ R) (P.π R 1) := by
  intro x
  rw [P.exact_boundary_π R (show (0:ℤ)+1=1 from rfl)]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (lcEquiv P.B R).surjective y
    refine ⟨z.comap P.boundHomeo.symm, ?_⟩
    rw [δ_def]
    exact congrArg (fun z => P.boundaryMap R _ (lcEquiv P.B R z))
      (LocallyConstant.ext fun p => congrArg z (P.boundHomeo.symm_apply_apply p))
  · rintro ⟨y, rfl⟩
    exact ⟨_, (δ_def ..).symm⟩

lemma π_zero_injective : Function.Injective (P.π R 0) := by
  intro x y h
  have hz : P.π R 0 (x-y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨z, hz⟩ := (P.exact_boundary_π R (show (-1:ℤ)+1=0 from rfl) _).mp hz
  have hb := (coeff_isGE R P.B).Rsections (-1) (by decide)
  let : Subsingleton ((coeff R P.B).Rsections.E (-1)) := hb
  let : Subsingleton (cohom R P.B (-1)) := by unfold cohom cochain; infer_instance
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

lemma h_zero_void
    (h : ∀ x : LocallyConstant P.X R, (∀ y : P.boundary, x y = 0) → x = 0) :
    Subsingleton (P.H R 0) := by
  have hz (x : P.H R 0) : x = 0 := by
    apply P.π_zero_injective
    obtain ⟨z, hz⟩ := (lcEquiv P.X R).surjective (P.π R 0 x)
    have h0 := (P.exact_π_inc R 0 _).mpr ⟨x, hz.symm⟩
    rw [pullH_lcEquiv, map_eq_zero_iff _ (lcEquiv P.B R).injective] at h0
    rw [← hz, h z, map_zero, map_zero]
    intro y
    obtain ⟨y, rfl⟩ := P.boundHomeo.surjective y
    exact DFunLike.congr_fun h0 y
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end
end SchPair

public section

lemma cohom_tuft {X : Scheme.{0}} [IsTuft X]
    (A : Type*) [AddCommGroup A] {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (cohom A X i) := by
  exact CxSh.tuft_exact (A := (coeff A X).god) (fun x => by
    have h : Subsingleton (((coeff A X).stalk x).E i) := Cx.single.subsingleton hi
    exact ((coeff A X).augment_qiso ⟨_, coeff_isGE A X⟩ x i).2.subsingleton)

namespace SchPair

variable (P : SchPair) {k : Type} [Field k] [IsAlgClosed k] (f : P.X ⟶ Sp k)
    [LocallyOfFiniteType f] [QuasiCompact f]

include f in
lemma tuft_of_finite_boundary (h : P.boundary.Finite) : IsTuft P.B := by
  have : Finite P.boundary := h
  have : Finite P.B := Finite.of_equiv _ P.boundHomeo.symm.toEquiv
  have : LocallyQuasiFinite (P.inc ≫ f) :=
    .of_finite_preimage_singleton _ fun _ => Set.toFinite _
  have : IsFinite (P.inc ≫ f) := .of_locallyQuasiFinite _
  exact IsTuft.of_integral (P.inc ≫ f) (isStrictCenter_field default)

variable [EtIntegralBC.{u}] (R : Type u) [Ring R]

include f in
lemma π_surjective (h : P.boundary.Finite) {i} (hi : i ≠ 0) :
    Function.Surjective (P.π R i) := by
  have := P.tuft_of_finite_boundary f h
  exact fun x => (P.exact_π_inc R i x).mp ((cohom_tuft R hi).elim ..)

end SchPair
end
end Et

/-! ## Inverse limits -/
public section

open Deep

variable {p : ℕ} [Fact p.Prime]

lemma Deep.ATower.Hom.mem_lim_range_of_ker
    {A : ATower p} {B : ATower p} (f : A.Hom B) (y : B.Lim) (hy : ∀ n, y n ∈ Set.range (f.f n))
    (hk : ∀ n x, f.f n x = 0 → ∃ x', f.f (n+1) x' = 0 ∧ A.map (Nat.le_succ n) x' = x) :
    y ∈ Set.range f.lim := by
  let L (n : ℕ) := {x // f.f n x = y n}
  have step (n : ℕ) (x : L n) : ∃ z : L (n+1), A.map (Nat.le_succ n) z = x := by
    obtain ⟨x', hx'⟩ := hy (n+1)
    obtain ⟨z, hz, h⟩ := hk n ((x : A.X n) - A.map (Nat.le_succ n) x')
      (by rw [map_sub, x.property, ← f.comm, hx', y.compat, sub_self])
    exact ⟨⟨z+x', by rw [map_add, hz, hx', zero_add]⟩, by dsimp; rw [map_add, h, sub_add_cancel]⟩
  choose s hs using step
  obtain ⟨a, ha⟩ := hy 0
  let u := Nat.rec (motive := L) ⟨a, ha⟩ s
  refine ⟨⟨fun n => (u n).val, ?_⟩, ATower.Lim.ext fun n => (u n).property⟩
  intro m n h
  induction h with
  | refl => exact A.map_self _
  | @step n h ih =>
      rw [← A.map_map h (Nat.le_succ _), show u _ = s _ (u n) from rfl, hs]
      exact ih

namespace Et

lemma tower_zero_surj (X : Scheme.{0}) {m n} (h : m ≤ n) :
    Function.Surjective ((tower X p 0).map h) := by
  have hs : Function.Surjective ((ATower.base p).map h) :=
    ZMod.castHom_surjective (pow_dvd_pow p h)
  choose a ha using hs
  intro x
  obtain ⟨z, rfl⟩ := (lcEquiv X (ZMod (p^m))).surjective x
  refine ⟨lcEquiv _ _ (z.map a), ?_⟩
  rw [tower_map, post_lcEquiv]
  exact congrArg _ (LocallyConstant.ext fun x => ha (z x))

namespace SchPair

variable [EtIntegralBC.{0}] (P : SchPair)

/-- Connecting morphism on towers. -/
def boundaryTower (p : ℕ) [Fact p.Prime] {i j} (h : i+1=j) :
    (Et.tower P.B p i).Hom (P.tower p j) where
  f n := (P.boundaryMap (ZMod (p^n)) h).toAddMonoidHom
  comm e x := P.post_boundary ((ATower.base p).map e) h x

@[simp] lemma boundaryTower_f {i j} (h : i+1=j) (n) :
    (P.boundaryTower p h).f n = (P.boundaryMap (ZMod (p^n)) h).toAddMonoidHom := by rfl

lemma lim_exact_boundary_π :
    Function.Exact (P.boundaryTower p (show (0:ℤ)+1=1 from rfl)).lim (P.πTower p 1).lim := by
  let h : (0:ℤ)+1=1 := rfl
  intro x
  constructor
  · intro hx
    refine (P.boundaryTower p h).mem_lim_range_of_ker x (fun n =>
      (P.exact_boundary_π _ h _).mp (congrArg (fun z => z.val n) hx)) ?_
    intro n y hy
    obtain ⟨z, rfl⟩ := (P.exact_inc_boundary _ h _).mp hy
    obtain ⟨z, rfl⟩ := tower_zero_surj _ (p := p) (Nat.le_succ n) z
    exact ⟨_, (P.exact_inc_boundary _ h _).mpr ⟨z, rfl⟩,
      (Et.pullTower p 0 P.inc).comm (Nat.le_succ n) z⟩
  · rintro ⟨y, rfl⟩
    exact ATower.Lim.ext fun n =>
      (P.exact_boundary_π (ZMod (p^n)) h _).mpr ⟨y n, rfl⟩

variable {k : Type} [Field k] [IsAlgClosed k] (f : P.X ⟶ Sp k)
    [LocallyOfFiniteType f] [QuasiCompact f]

include f in
lemma lim_π_surjective (h : P.boundary.Finite) {i} (hi : i ≠ 0) :
    Function.Surjective (P.πTower p i).lim := by
  have := P.tuft_of_finite_boundary f h
  intro x
  refine (P.πTower p i).mem_lim_range_of_ker x
    (fun n => P.π_surjective f _ h hi _) ?_
  intro n y hy
  have s (j) : Function.Surjective ((Et.tower P.B p j).map (Nat.le_succ n)) := by
    by_cases hj : j = 0
    · subst j; exact tower_zero_surj P.B (p := p) _
    exact fun z => ⟨(0 : cohom (ZMod (p^(n+1))) P.B j), (cohom_tuft _ hj).elim ..⟩
  obtain ⟨z, rfl⟩ := (P.exact_boundary_π _ (sub_add_cancel i 1) _).mp hy
  obtain ⟨z, rfl⟩ := s _ z
  exact ⟨_, (P.exact_boundary_π _ (sub_add_cancel i 1) _).mpr ⟨z, rfl⟩,
    (P.boundaryTower p (sub_add_cancel i 1)).comm (Nat.le_succ n) z⟩

end SchPair
end Et
end

namespace Et.SchPair

variable [EtIntegralBC.{u}] {P Q : SchPair} (R : Type u) [Ring R]

attribute [local irreducible] Cx.Hom.H

/-- Restriction to a closed subscheme picking out a cut detects that cut. -/
public lemma cut_detect (f : P.Hom Q) [IsClosedImmersion f.map] (d : Q.Cut)
    (h : P.boundary = f.map ⁻¹' Q.boundary)
    (hcut : ∀ x ∈ Q.interior, x ∈ d ↔ x ∈ Set.range f.map) (i) (x) :
    f.pull R i x = 0 → Q.cut R d i x = 0 := by
  let u := Q.cutMap (coeff R Q.X) d
  let D := u.range
  let e := D.lift u (fun _ _ x => ⟨x, rfl⟩)
  let a := (f.arrow R).comp D.ι.arrow
  have ha : a.IsPull := by
    intro p n
    let q := p.push f.map
    refine ⟨fun y z hy => Subtype.ext (Subtype.ext ((by have := congrArg Subtype.val hy; exact this))), ?_⟩
    intro y
    by_cases hp : p.center ∈ P.interior
    · have hq : q.center ∈ Q.interior := by
        change p.center ∉ f.map ⁻¹' Q.boundary
        rwa [← h]
      have hd : q.center ∈ d := (hcut _ hq).mpr ⟨p.center, rfl⟩
      let z : ((Q.F R).stalk q).E n := ⟨y.1, fun hx => (hx hq).elim⟩
      exact ⟨⟨z, z, by change ((Q.cutMap _ d).app q).f n z = z; rw [cutMap_pos _ _ hd]; rfl⟩, rfl⟩
    · exact ⟨0, (P.bang_void _ (not_not.mp hp) _).elim ..⟩
  have hai : a.rg.Qiso := by
    refine Arrow.rg_qiso_of_closed_support f.map a (Geom.id_comp _)
      ⟨_, (P.bangSub _).isGE_cx (coeff_isGE R P.X)⟩
      (fun p => Cx.Hom.qiso_of_bijective _ (ha p)) ?_
    intro p hp n
    have hd : p.center ∉ d := fun hm => hp ((hcut _ (Cut.inside hm)).mp hm)
    have : Subsingleton ((D.cx.stalk p).E n) := by
      constructor
      rintro ⟨y, w, h⟩ ⟨z, w', h'⟩
      subst y z
      apply Subtype.ext
      change ((Q.cutMap _ d).app p).f n w = ((Q.cutMap _ d).app p).f n w'
      rw [cutMap_neg _ _ hd]
      rfl
    infer_instance
  intro hx
  have hz : f.pull R i (Q.cut R d i x) = 0 := by
    rw [← cut_pull R f ⊤ d, hx, map_zero]
    intro p hp
    refine iff_of_true ?_ ((hcut _ hp).mpr ⟨p, rfl⟩)
    change p ∉ P.boundary
    rw [h]; exact hp
  rw [Hom.pull_apply, cut_apply] at hz
  rw [cut_apply]
  change (f.arrow R).rg.H i ((D.ι.comp e).rg.H i x) = 0 at hz
  change (D.ι.comp e).rg.H i x = 0
  rw [Hom.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply] at hz ⊢
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Hom.rg_arrow, ← Arrow.rg_comp] at hz
  rw [(map_eq_zero_iff _ (hai i).1).mp hz, map_zero]

/-- Pullbacks agree on a cut if the maps agree on its closed points. -/
public lemma cut_pull_congr {k : Type} [Field k] [IsAlgClosed k]
    (f g : P.Hom Q) (a : Q.X ⟶ Sp k) [LocallyOfFiniteType a] [IsSeparated a]
    [LocallyOfFiniteType (f.map ≫ a)] (ha : f.map ≫ a = g.map ≫ a)
    (c : P.Cut) (h : ∀ x ∈ c, IsClosed {x} → f.map x = g.map x) (i) (x) :
    P.cut R c i (f.pull R i x) = P.cut R c i (g.pull R i x) := by
  let Z : SchPair := ⟨P.X, closure (c : Set P.X), isClosed_closure⟩
  let T : SchPair := ⟨Z.B, Z.inc ⁻¹' P.boundary, P.closed.preimage Z.inc.continuous⟩
  let t : T.Hom P := ⟨Z.inc, fun _ h => h⟩
  have he : t.trans f = t.trans g := by
    have : LocallyOfFiniteType ((Z.inc ≫ f.map) ≫ a) := by
      rw [Category.assoc]; infer_instance
    apply Hom.ext
    change Z.inc ≫ f.map = Z.inc ≫ g.map
    apply ext_of_apply_eq a (Z.inc ⁻¹' (c : Set P.X))
      (c.isOpen.preimage Z.inc.continuous).isLocallyClosed
    · intro z
      rw [Z.inc.isClosedEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image,
        Set.image_preimage_eq_of_subset (show (c : Set P.X) ⊆ Set.range Z.inc from Z.range_inc.symm ▸ subset_closure)]
      exact Z.inc_mem z

    · intro z hz hz'
      exact h _ hz (Set.image_singleton ▸ Z.inc.isClosedEmbedding.isClosedMap _ hz')
    · rw [Category.assoc, Category.assoc, ha]
  have : IsClosedImmersion t.map := inferInstanceAs (IsClosedImmersion Z.inc)
  rw [← sub_eq_zero, ← map_sub]
  refine cut_detect R t c rfl ?_ _ _ ?_
  · intro y hy
    change y ∈ c ↔ y ∈ Set.range Z.inc
    rw [Z.range_inc]
    exact ⟨fun h => subset_closure h, fun h =>
      (closure_minimal Set.subset_union_left c.closed_union_boundary h).resolve_right hy⟩
  · rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Hom.pull_trans,
      ← Hom.pull_trans, he, sub_self]

end Et.SchPair
end OAI.NumberTheory.Transcendence
