module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Acyclic
public import OAI.NumberTheory.Transcendence.Deep.RZ.Curve
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushCart
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.Cx.HomScalar
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Perfect

/-!
# Rigidity on Riemann–Zariski spaces

Let `V` be a valuation ring of an algebraically closed field `k` of
characteristic zero. We prove that for every algebraically closed extension
`Ω`,

  `V/n → RΓ(RZ(Ω/V), O/n)`

is a quasi-isomorphism, for every positive integer `n`.

Here `RZ(F/A)` for `A ⊆ F` is the space of valuation rings of `F` containing
`A`, and `O` is its structure sheaf of rings. See `Basic`, `Sheaf`,
`Rigidity` for definitions and statement. We call `F` **rigid** over `V`
if `V` maps to `F` (by an embedding) and the analogous condition holds for
`F` (with a fixed `n`).

## The argument

The map is injective on cohomology for any `F/k`, by extending `V` to
`F`. Thus our task is to show that all cohomology classes come from `V/n`
if the extension field is algebraically closed.

We have (`Pull`) functoriality in fields and even places; write `H(F/A)`
for the cohomology in any fixed degree. We also have continuity:
* (`Acyclic`) For `A ⊂ F ⊂ E`, the derived push on `RZ(F/A)` of `O/n` on
  `RZ(E/A)`, has stalk at a point `W` given by the derived cohomology on
  `RZ(E/W)`. Thus if `E` is rigid over every such `W`, then pullback
  identifies `H(F/A) = H(E/A)`. In particular, rigidity composes.
* (`Continuity`) Classes descend in filtered unions of fields.

A second ingredient is binary cutting (`Cut`, `Acyclic`): a criterion
in terms of integral closures for acyclicity for `O`. It applies to:
* algebraic extensions with valuation base;
* purely transcendental extensions of degree one over algebraically
  closed fields, with valuation base.

Since in the second case even global sections are constant, it gives
**rigidity for the line** (acyclicity for `O` passes to `O/n` and computes
its global sections).

In this file, we use the first case to obtain **trace**.
For a finite extension `F ⊆ E` in characteristic zero, `A ⊆ F`, and
any further algebraically closed extension `M`, we prove:

> The sum of pulls `H(E/A) → H(M/A)` over embeddings over `F` lands in
> the image of `H(F/A)`.

This is a cohomological version of the elementary fact that the sum
of conjugates of an integral function is its trace. We prove this
using the description above of stalks of derived push: it suffices to
prove such image containment on degree-zero cohomology of stalks.
Here the acyclicity result gives exactly what's needed: on the stalk
at `W`, the derived push from `E` is concentrated in degree zero with
sections represented by functions (elements of `E` integral over `W`).
Also we need that `W/n` injects into the degree-zero cohomology of the
stalk for `M`.

Finally, let `Ω/k` be algebraically closed of transcendence degree 1.
Let `α` be a class in `H(Ω/V)`, coming from `H(K/V)` where `K/k` is a
curve field. We show that `α` comes from `H(k/V)`. This is the key step,
proved using `Curve` (with `Plane`, `Model`, `Incidence`), a direct
incidence-style, zero-cycle argument:

View our class on `K` as defining a function on places to `Ω` by
pullback, valued in the quotient of `H(Ω/V)` by the image of `H(k/V)`.
It vanishes on places via `k`. Moreover it has **constant trace along
the line**: for a place into a finite extension of `Ω(t)`, if we take
all conjugates and then specialize to `Ω` along any place, the sum of
the resulting function values doesn't depend on this specializing
place. Indeed, by trace the sum of the conjugate classes comes from
`H(Ω(t)/V)`, hence by line rigidity it even comes from `H(Ω/V)`.
Thus by the curve lemma (`Test.vanish`), using the fact that this
function takes values in a group killed by `n`, its value is zero
on any embedding over `k`. This proves the claim on `α`.

This proves the theorem in transcendence degree 1. We finish in general
by composing such extensions and passing to filtered unions.

## Assembly

The external nodes used are continuity on coherent site towers
and a local slice lemma on topological spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Function Set

/-! ## A tool for image containment on global cohomology -/

section

variable {S : Site} {X : CxSh S} {Y : CxSh S} {Z : CxSh S}

private lemma stalk_factor {A : AbSh S} {B : AbSh S} {C : AbSh S}
    (f : A.Hom B) (g : C.Hom B) (inj : ∀ p, Injective (g.app p))
    (im : ∀ p x, f.app p x ∈ range (g.app p)) :
    ∃ h, g.comp h = f := by
  choose l hl using im
  refine ⟨{ app := fun p =>
              { toFun := l p
                map_zero' := inj p (by rw [hl,map_zero,map_zero])
                map_add' := fun a b => inj p (by rw [hl,map_add,map_add,hl,hl]) }
            map := fun _ _ hs => g.map.reflect inj ((f.map hs).congr fun p _ => (hl p _).symm) },
    AbSh.Hom.ext (funext fun p => AddMonoidHom.ext (hl p))⟩

open CxSh.truncLE

lemma qiso_proj {n : ℤ} (h : X.IsHGE n) :
    (proj X n).Qiso := by
  intro p i
  obtain rfl | hi := eq_or_ne i n
  · exact Cx.truncLE.proj_H_bijective
  let Z := (AbSh.single n (X.H n)).stalk p
  have hlo : Z.IsGE n := Cx.single.isGE
  have hhi : Z.IsLE n := Cx.single.isLE
  have : Subsingleton (Z.H i) := hi.lt_or_gt.elim (hlo.H i) (hhi.H i)
  refine ⟨fun a b _ => ?_, fun x => ⟨0,Subsingleton.elim ..⟩⟩
  rcases hi.lt_or_gt with lt|lt
  · exact (qisoLE (X := X) p i lt.le).1 ((h p i lt).elim ..)
  · exact (isLE (X := X) |>.H p i lt).elim ..

private lemma rg_rg (g : Y.Hom Z) (f : X.Hom Y) (i : ℤ) (x) :
    g.rg.H i (f.rg.H i x) = (g.comp f).rg.H i x := by
  rw [CxSh.Hom.rg_comp,Cx.Hom.comp_H,AddMonoidHom.comp_apply]

/-- Suppose `X` bounded above by n, `Y,Z` below by n (homologically), and
that the map from Z to Y is injective on n-th cohomology with image containing
the image of X. Then on hypercohomology, we have the same image containment. -/
lemma image_rg {n : ℤ} (hx : X.IsHLE n) (hy : Y.IsHGE n) (hz : Z.IsHGE n)
    (f : X.Hom Y) (g : Z.Hom Y) (inj : ∀ p, Injective ((g.app p).H n))
    (im : ∀ p x, (f.app p).H n x ∈ range ((g.app p).H n))
    (i : ℤ) (a) :
    f.rg.H i a ∈ range (g.rg.H i) := by
  obtain ⟨h,eq⟩ := stalk_factor (f.H n) (g.H n) inj im
  obtain ⟨x,rfl⟩ := ((qiso_iff.mpr hx).rg i).2 a
  obtain ⟨z,lift⟩ := ((qiso_proj hz).rg i).2
    ((h.single n).rg.H i ((proj X n).rg.H i x))
  have comm : (g.restrict (mapsTo' g n)).rg.H i z = (f.restrict (mapsTo' f n)).rg.H i x := by
    apply ((qiso_proj hy).rg i).1
    rw [rg_rg,rg_rg,← naturality',← naturality',← rg_rg,lift,rg_rg,
        ← AbSh.Hom.single_comp,eq,rg_rg]
  refine ⟨(Z.truncLE n).ι.rg.H i z,?_⟩
  rw [rg_rg,rg_rg, ← g.ι_restrict (mapsTo' g n), ← f.ι_restrict (mapsTo' f n),
    ← rg_rg,comm,rg_rg]

end

/-! ## Naturality of the fiber description -/

open CxSh

attribute [local implicit_reducible] Geom.comp Geom.id

private theorem RpushOver_natural
    {S : Type} [TopologicalSpace S]
    {X Y X' Y' : Site} {A : CxSh X} {B : CxSh Y} {A' : CxSh X'} {B' : CxSh Y'}
    (f : Geom X (TopSite S)) (g : Geom Y (TopSite S))
    (u : A.Arrow B) (u' : A'.Arrow B')
    (v : A.Arrow A') (w : B.Arrow B')
    (h : g = f.comp u.base)
    (p : S)
    (τ : (Geom.constPt _ p).Trans (f.comp v.base))
    (σ : (Geom.constPt _ p).Trans (g.comp w.base))
    (sq : w.comp u = u'.comp v) :
    (w.RpushFiber g p σ).comp ((u.RpushOver h).app p) =
      u'.rg.comp (v.RpushFiber f p τ) := by
  refine (w.RpushFiber_Rpush u g f (.id _) ((Geom.id_comp _).trans h) p σ _ rfl).trans ?_
  refine Eq.trans ?_ (v.RpushFiber_post f p τ u'
    ((τ.prePt u'.base).cast rfl (Geom.comp_assoc ..)) (fun _ => Subsingleton.elim ..)).symm
  exact Arrow.RpushFiber_congr sq (Subsingleton.elim ..)

variable {K L M : Type} [Field K] [Field L] [Field M]
  {A : Set K} {B : Set L} {C : Set M}

namespace Extension

structure Emb (e : Extension A B) (d : Extension A C) where
  hom : L →+* M
  comm : hom.comp e.hom = d.hom

namespace Emb

variable {e : Extension A B} {d : Extension A C} (u : Emb e d)

abbrev map : OverMap B C := .ofHom u.hom (by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := e.image.symm.subset hb
  exact d.image.subset ⟨a,ha,(DFunLike.congr_fun u.comm a).symm⟩)

abbrev mapFiber (p : space A) : OverMap (e.fiber p) (d.fiber p) :=
  .overHom _ u.hom u.comm

lemma map_comp : u.map.comp e.arrow = d.arrow :=
  OverMap.ext ((Place.ofHom_comp ..).symm.trans (congrArg _ u.comm))

lemma geom_comp : d.arrow.geom = e.arrow.geom.comp u.map.geom :=
  (congrArg OverMap.geom u.map_comp).symm.trans (TopSite.geom_ext fun _ => rfl)

lemma sq (p : space A) :
    (d.inclFiber p).comp u.map = (u.mapFiber p).comp (e.inclFiber p) :=
  OverMap.ext ((Place.id_comp _).trans (Place.comp_id _).symm)

def directMap (n : ℕ) : (e.direct n).Hom (d.direct n) :=
  (u.map.coeffArrow n).RpushOver u.geom_comp

lemma leray (n : ℕ) (i : ℤ) (a) :
    (u.directMap n).rg.H i (e.leray n i a) =
      d.leray n i (u.map.pullMod n i a) := by
  have h := Cx.Hom.congr_H ((u.map.coeffArrow n).RpushOver_leray u.geom_comp) a
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H] at h
  exact h

lemma fiber (p : space A) (n : ℕ) (i : ℤ) (x) :
    (d.fiberMap n p).H i (((u.directMap n).app p).H i x) =
      (u.mapFiber p).pullMod n i ((e.fiberMap n p).H i x) := by
  have h := Cx.Hom.congr_H (RpushOver_natural _ _
    (u.map.coeffArrow n) ((u.mapFiber p).coeffArrow n)
    ((e.inclFiber p).coeffArrow n) ((d.inclFiber p).coeffArrow n)
    u.geom_comp p (e.fiberTrans p) (d.fiberTrans p)
    (by rw [← OverMap.comp_coeffArrow, ← OverMap.comp_coeffArrow, u.sq])) x
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H] at h
  exact h

end Emb

/-! ## Transfer -/

variable {ι : Type*} [Fintype ι] (e : Extension A B) (d : Extension A C)
  (u : ι → Emb e d)
  (hsum : ∀ a : L, ∑ j, (u j).hom a ∈ range d.hom)
  (n : ℕ)

include hsum in
private lemma sum_regular (p : space A)
    (a : regular (RZ.over (e.fiber p))) :
    ∑ j, ((u j).mapFiber p).pullMod n 0 (regularClass (e.fiber p) n a) ∈
      range ((baseMap d.hom p.1.1 n).H 0) := by
  let b (j) : regular (RZ.over (d.fiber p)) :=
    ⟨(u j).hom a, fun w hw =>
      a.2 _ (((u j).mapFiber p).map ⟨w,hw⟩).2⟩
  have k (j) := ((u j).mapFiber p).pull_regularClass n a (b j) rfl
  simp_rw [k, ← map_sum]
  obtain ⟨t,ht⟩ := hsum a
  have eq : d.hom t = (↑(∑ j, b j) : M) := by simp [b,ht]
  have mem : t ∈ p.1.1.toSubring := by
    rw [← regular_over_valuation, regular_restrict_over d.hom]
    change d.hom t ∈ regular (RZ.over (d.fiber p))
    rw [eq]
    exact (∑ j, b j).2
  refine ⟨_, (baseMap_regularClass d.hom p.1.1 n ⟨t,mem⟩).trans ?_⟩
  exact congrArg _ (Subtype.ext eq)

private def transferMap : (e.direct n).Hom (d.direct n) :=
  ∑ j, (u j).directMap n

private lemma transferMap_leray (i : ℤ) (a) :
    (transferMap e d u n).rg.H i (e.leray n i a) =
      d.leray n i (∑ j, (u j).map.pullMod n i a) := by
  change (Hom.rgAdd (∑ j, (u j).directMap n)).H i _ = _
  rw [map_sum,Cx.Hom.sum_H,AddMonoidHom.finsetSum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => (u j).leray n i a

private lemma transferMap_fiber (p : space A) (i : ℤ) (x) :
    (d.fiberMap n p).H i (((transferMap e d u n).app p).H i x) =
      ∑ j, ((u j).mapFiber p).pullMod n i ((e.fiberMap n p).H i x) := by
  change (d.fiberMap n p).H i ((Hom.appAdd p (∑ j, (u j).directMap n)).H i x) = _
  rw [map_sum,Cx.Hom.sum_H,AddMonoidHom.finsetSum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => (u j).fiber p n i x

lemma unit_injective (hn : (n : K) ≠ 0) (p : space A) (i : ℤ) :
    Injective (((e.unit n).app p).H i) := by
  intro x y h
  apply baseMap_injective e.hom p.1.1 n hn i
  rw [← fiberMap_unit_H, ← fiberMap_unit_H,h]

variable [TopSite.LocalSlice.{0,0}] [SiteTower.Continuity.{0,0,0,0,0}]
  (hn : (n : K) ≠ 0) (he : ∀ p, (O (e.fiber p)).Acyclic)

include hn he

lemma isHLE_direct : (e.direct n).IsHLE 0 := by
  intro p i hi
  have := (acyclic_Omod (he p) n (cast_ne_of_hom e.hom hn)) i hi
  exact (e.qiso_fiberMap n p i).1.subsingleton

include hsum

private lemma image_fiber (p : space A) (x) :
    ((transferMap e d u n).app p).H 0 x ∈ range (((d.unit n).app p).H 0) := by
  obtain ⟨a,h⟩ := regularClass_surjective (he p) n (cast_ne_of_hom e.hom hn)
    ((e.fiberMap n p).H 0 x)
  obtain ⟨z,hz⟩ := sum_regular e d u hsum n p a
  refine ⟨z,(d.qiso_fiberMap n p 0).1 ?_⟩
  rw [d.fiberMap_unit_H,transferMap_fiber,← h]
  exact hz

theorem transfer (i : ℤ) (a : (Omod B n).H i) :
    ∑ j, (u j).map.pullMod n i a ∈ range (d.arrow.pullMod n i) := by
  obtain ⟨b,h⟩ := image_rg
    (e.isHLE_direct n hn he)
    ((AbSh.single.isGE (Omod C n) 0).Rpush d.arrow.geom).H
    (AbSh.single.isGE (Omod A n) 0).H
    (transferMap e d u n) (d.unit n)
    (fun p => d.unit_injective n hn p 0)
    (image_fiber e d u hsum n hn he)
    i (e.leray n i a)
  refine ⟨b,(d.leray n i).injective ?_⟩
  rw [d.leray_pullMod,← transferMap_leray]
  exact h

end Extension

section Algebraic

open OverMap

variable {k : Type} [Field k] [Algebra K L] [Algebra K M]
  (f : k →+* K)

theorem comm_emb (σ : L →ₐ[K] M) :
    σ.toRingHom.comp ((algebraMap K L).comp f) = (algebraMap K M).comp f :=
  RingHom.ext fun _ => σ.commutes _

variable [TopSite.LocalSlice.{0,0}] [SiteTower.Continuity.{0,0,0,0,0}]
  [CharZero K] [FiniteDimensional K L] [IsAlgClosed M]

theorem transfer [ft : Fintype (L →ₐ[K] M)]
    (S : Set k) (n : ℕ) (hn : n ≠ 0) (i : ℤ)
    (a : (Omod (transport ((algebraMap K L).comp f) S) n).H i) :
    ∑ σ : L →ₐ[K] M, (overHom S σ.toRingHom (comm_emb f σ)).pullMod n i a ∈
      range ((overHom S (algebraMap K M) (f := f) rfl).pullMod n i) := by
  let e := Extension.over S (algebraMap K L) (f := f) rfl
  let d := Extension.over S (algebraMap K M) (f := f) rfl
  let u (σ : L →ₐ[K] M) : e.Emb d := ⟨σ.toRingHom, RingHom.ext fun _ => σ.commutes _⟩
  refine Extension.transfer e d u ?_ n (Nat.cast_ne_zero.mpr hn)
    (fun p => acyclic_algebraic (K := L) p.1.1) i a
  intro x
  refine ⟨Algebra.trace K L x,?_⟩
  change (algebraMap K M) ((Algebra.trace K L) x) = ∑ σ : L →ₐ[K] M, σ x
  rw [trace_eq_sum_embeddings]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

end Algebraic

end OAI.NumberTheory.Transcendence.RZ

/-! ## Rigidity for algebraic closures of function fields -/

namespace OAI.NumberTheory.Transcendence.RZ

open Set OverMap

variable {k K Ω : Type} [Field k] [Field K] [Field Ω]

lemma kill (A : Set K) (n : ℕ) (i : ℤ) (x : (Omod A n).H i) : n • x = 0 := by
  have e : n • AbSh.Hom.id (Omod A n) = 0 := by
    refine AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun y => ?_)
    change n • y = 0
    rw [nsmul_eq_mul]
    rw [show (n : (Omod A n).stalk p) = 0 from (structureRing A).mod_natCast n p, zero_mul]
  have h := congrArg (AbSh.Hom.HAdd i) e
  rw [map_nsmul,map_zero] at h
  change n • (AbSh.Hom.id (Omod A n)).H i = _ at h
  rw [AbSh.Hom.id_H] at h
  exact DFunLike.congr_fun h x

variable [TopSite.LocalSlice.{0,0}] [SiteTower.Continuity.{0,0,0,0,0}]

theorem rigid_ratFunc [IsAlgClosed k] (V : ValuationSubring k) (n : ℕ) (hn : (n : k) ≠ 0) :
    Rigid (algebraMap k (RatFunc k)) V n := by
  refine rigid_line ?_ RatFunc.adjoin_X V n hn
  rintro ⟨a,ha⟩
  exact RatFunc.transcendental_X (ha ▸ isAlgebraic_algebraMap a)

namespace Curve

section

variable (g : k →+* Ω) (S : Set k)

private abbrev lineBase (g : k →+* Ω) := (algebraMap Ω (Line Ω)).comp g

private abbrev toLine : OverMap (transport g S) (transport (lineBase g) S) :=
  overHom S _ rfl

variable {L M : Type} [Field L] [Field M] [Algebra (Line Ω) L] [Algebra (Line Ω) M]

private abbrev toField (L : Type) [Field L] [Algebra (Line Ω) L] :=
  overHom S (f := lineBase g) (algebraMap (Line Ω) L) rfl

private abbrev fromField (p : Place M Ω) (hp : p.Over (via Ω M) (.id Ω)) :
    OverMap (transport ((via Ω M).comp g) S) (transport g S) :=
  overPlace S p (fun _ => hp _)

private abbrev viaEmb (σ : L →ₐ[Line Ω] M) :=
  overHom S σ.toRingHom (comm_emb (lineBase g) σ)

omit [TopSite.LocalSlice.{0,0}] [SiteTower.Continuity.{0,0,0,0,0}] in
private lemma retract (p : Place M Ω) (hp : p.Over (via Ω M) (.id Ω)) :
    (fromField g S p hp).comp ((toField g S M).comp (toLine g S)) = .id _ := by
  symm
  refine OverMap.ext (Place.ext ?_)
  intro x y e
  obtain rfl : x = y := e
  exact ⟨via Ω M x,⟨algebraMap Ω (Line Ω) x,rfl,rfl⟩,hp x⟩

private lemma transfer_line [IsAlgClosed Ω] [CharZero Ω] [FiniteDimensional (Line Ω) L]
    [IsAlgClosed M] [Fintype (L →ₐ[Line Ω] M)]
    (n : ℕ) (hn : n ≠ 0) (i : ℤ)
    (x : (Omod (transport ((via Ω L).comp g) S) n).H i) :
    ∑ σ : L →ₐ[Line Ω] M, (viaEmb g S σ).pullMod n i x ∈
      range (((toField g S M).comp (toLine g S)).pullMod n i) := by
  obtain ⟨y,hy⟩ := transfer (M := M) (L := L) (lineBase g) S n hn i x
  have onto : Function.Surjective ((toLine g S).pullMod n i) :=
    (bijective_overHom _ _ rfl _ (fun _ =>
      rigid_ratFunc _ n (Nat.cast_ne_zero.mpr hn)) _).2
  obtain ⟨z,rfl⟩ := onto y
  exact ⟨z, by rw [← pullMod_pullMod]; exact hy⟩

end

abbrev start (S : Set k) (g : k →+* Ω) :
    OverMap (transport (RingHom.id k) S) (transport g S) :=
  overHom S g rfl

variable [CharZero k] [IsAlgClosed Ω]

private lemma test (S : Set k) (f : k →+* K) (g : k →+* Ω)
    (n : ℕ) (hn : n ≠ 0) (i : ℤ)
    (x : (Omod (transport f S) n).H i)
    {G : Type} [AddCommGroup G]
    (φ : (Omod (transport g S) n).H i →+ G)
    (hφ : ∀ y, φ ((start S g).pullMod n i y) = 0)
    {δ : Place K Ω → G}
    (hδ : ∀ u : OverMap (transport f S) (transport g S),
      δ u.place = φ (u.pullMod n i x)) :
    Test f g δ where
  base p hp := by
    refine (hδ ((start S g).comp (overPlace S p hp))).trans ?_
    rw [← pullMod_pullMod,hφ]
  trace := by
    intro M _ _ _ _ L _ _ _ _ p hp q q' hq hq'
    have : CharZero Ω := charZero_of_injective_ringHom g.injective
    let v := overPlace S p hp
    obtain ⟨z,hz⟩ := transfer_line (M := M) (L := L) g S n hn i (v.pullMod n i x)
    have eval (r : Place M Ω) (hr : r.Over (via Ω M) (.id Ω)) :
        ∑ σ : L →ₐ[Line Ω] M, δ (r.comp ((Place.ofHom σ.toRingHom).comp p)) = φ z := by
      have key (σ : L →ₐ[Line Ω] M) :
          δ (r.comp ((Place.ofHom σ.toRingHom).comp p)) =
            φ ((fromField g S r hr).pullMod n i ((viaEmb g S σ).pullMod n i (v.pullMod n i x))) := by
        refine (hδ ((fromField g S r hr).comp ((viaEmb g S σ).comp v))).trans ?_
        rw [←pullMod_pullMod, ←pullMod_pullMod]
      simp_rw [key]
      rw [←map_sum,←map_sum,←hz,pullMod_pullMod,retract,id_pullMod]
      rfl
    exact (eval q hq).trans (eval q' hq').symm

theorem pull_mem [IsAlgClosed k] [Algebra (Line k) K] [FiniteDimensional (Line k) K]
    (S : Set k) (g : k →+* Ω)
    (n : ℕ) (hn : n ≠ 0) (i : ℤ) (j : K →+* Ω) (hj : j.comp (via k K) = g)
    (x : (Omod (transport (via k K) S) n).H i) :
    (overHom S j hj).pullMod n i x ∈ range ((start S g).pullMod n i) := by
  let N := ((start S g).pullMod n i).range
  let φ := QuotientAddGroup.mk' N
  let δ := Function.extend (fun u : OverMap (transport (via k K) S) (transport g S) => u.place)
    (fun u => φ (u.pullMod n i x)) (fun _ => 0)
  have hd (u : OverMap (transport (via k K) S) (transport g S)) : δ u.place = φ (u.pullMod n i x) :=
    Function.Injective.extend_apply (fun _ _ => OverMap.ext) _ _ _
  have t := test S _ g n hn i x φ
    (fun y => (QuotientAddGroup.eq_zero_iff (N := N) _).mpr ⟨y,rfl⟩) hd
  refine (QuotientAddGroup.eq_zero_iff (N := N) _).mp
    ((hd (overHom S j hj)).symm.trans (t.vanish n hn ?_ j hj))
  intro z
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N z
  rw [← map_nsmul, kill,map_zero]

end Curve

open IntermediateField

omit [TopSite.LocalSlice.{0,0}] in
theorem descent_fg [Algebra K Ω] (S : Set k) (f : k →+* K) (n : ℕ) (m : ℤ)
    (x : (Omod (transport ((algebraMap K Ω).comp f) S) n).H m) :
    ∃ (s : Finset Ω), ∃ a,
      (overHom S (adjoin K (s : Set Ω)).val.toRingHom
        (f := (algebraMap K _).comp f) (g := (algebraMap K Ω).comp f) rfl).pullMod n m a = x := by
  classical
  let F (s : Finset Ω) := adjoin K (s : Set Ω)
  refine exists_pullMod ((algebraMap K Ω).comp f)
    (fun s => F s) (fun s => (algebraMap K (F s)).comp f)
    (fun s => (F s).val.toRingHom) (fun _ => rfl)
    (fun _ _ h => (IntermediateField.inclusion (adjoin.mono K _ _ h)).toRingHom)
    (fun _ _ _ => rfl) ?_ S n m x
  exact fun z => ⟨{z},⟨z,subset_adjoin _ _ (Finset.mem_singleton_self _)⟩,rfl⟩

open Curve

/-- Rigidity for algebraic closures of function fields. -/
theorem rigid_curve [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω]
    [Algebra (Line k) Ω] [Algebra.IsAlgebraic (Line k) Ω]
    (V : ValuationSubring k) (n : ℕ) (hn : n ≠ 0) :
    Rigid (via k Ω) V n := by
  have h := rigid_surjective (.id k) (fun x => ⟨_,rfl⟩) V n (Nat.cast_ne_zero.mpr hn)
  refine OverMap.rigid_of_surjective (start (V : Set k) (via k Ω))
    (fun _ => rfl) (Nat.cast_ne_zero.mpr hn) h (fun i x => ?_)
  obtain ⟨s,y,rfl⟩ := descent_fg (V : Set k) (algebraMap k (Line k)) n i x
  let F := adjoin (Line k) (s : Set Ω)
  have : FiniteDimensional (Line k) F :=
    finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  exact pull_mem _ (via k Ω) n hn i F.val.toRingHom rfl y

/-! ## Rigidity for arbitrary algebraically closed extensions -/

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω]
  (f : k →+* Ω) (V : ValuationSubring k) (n : ℕ) (hn : n ≠ 0)

include hn

private lemma rigid_enough (s : Finset Ω) :
    ∃ (E : Type) (_ : Field E) (_ : IsAlgClosed E) (g : k →+* E) (j : E →+* Ω),
      j.comp g = f ∧ (s : Set Ω) ⊆ range j ∧ Rigid g V n := by
  classical
  have h : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
  induction s using Finset.induction with
  | empty =>
    exact ⟨k,_,inferInstance,.id k,f,rfl, by simp, rigid_surjective _ (fun _ => ⟨_,rfl⟩) V n h⟩
  | @insert x s _ ih =>
    obtain ⟨E,_,_,g,j,eq,sub,r⟩ := ih
    rw [Finset.coe_insert]
    by_cases hx : x ∈ range j
    · exact ⟨E,_,inferInstance,g,j,eq,insert_subset hx sub,r⟩
    have : CharZero E := charZero_of_injective_ringHom g.injective
    let := j.toAlgebra
    have tr : Transcendental E x := fun ha =>
      hx (mem_range_of_isIntegral ha.isIntegral)
    let a : Line E →ₐ[E] Ω :=
      E⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x tr).toAlgHom
    let := a.toRingHom.toAlgebra
    let L := AlgebraicClosure (Line E)
    let b : L →ₐ[Line E] Ω := IsAlgClosed.lift
    have comm (y : E) : b (via E L y) = j y :=
      (b.commutes _).trans (a.commutes _)
    refine ⟨L,_,inferInstance,(via E L).comp g,b.toRingHom,
      (RingHom.ext fun _ => comm _).trans eq,insert_subset ?_ (sub.trans ?_),
      rigid_trans (via E L) rfl h r (fun _ => rigid_curve _ n hn)⟩
    · exact ⟨_, (b.commutes RatFunc.X).trans (RatFunc.algEquivOfTranscendental_X x tr)⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨_,comm y⟩

theorem rigid : Rigid f V n := by
  let := f.toAlgebra
  refine rigid_of_surjective _ _ _ (Nat.cast_ne_zero.mpr hn) fun i x => ?_
  obtain ⟨s,y,hy⟩ := descent_fg (Ω := Ω) (V : Set k) (RingHom.id k) n i x
  let F := adjoin k (s : Set Ω)
  let v : OverMap (transported (algebraMap k F) V) (transported f V) :=
    overHom (V : Set k) F.val.toRingHom rfl
  change v.pullMod n i y = x at hy
  obtain ⟨E,_,_,g,j,eq,sub,r⟩ := rigid_enough f V n hn s
  let := g.toAlgebra
  let a : E →ₐ[k] Ω := ⟨j,DFunLike.congr_fun eq⟩
  have h : F ≤ a.fieldRange := adjoin_le_iff.mpr sub
  let b := a.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion h)
  have comp : j.comp b.toRingHom = F.val.toRingHom :=
    RingHom.ext fun z => congrArg Subtype.val
      (a.equivFieldRange.apply_symm_apply (IntermediateField.inclusion h z))
  let u : OverMap (transported (algebraMap k F) V) (transported g V) :=
    overHom (V : Set k) b.toRingHom (RingHom.ext b.commutes)
  let w : OverMap (transported g V) (transported f V) := overHom _ j eq
  have e : w.comp u = v :=
    OverMap.ext ((Place.ofHom_comp ..).symm.trans (congrArg _ comp))
  obtain ⟨z,hz⟩ := (r i).2 (u.pullMod n i y)
  refine ⟨z, (w.pullMod_baseMap (DFunLike.congr_fun eq) n i z).symm.trans ?_⟩
  rw [hz,pullMod_pullMod,e,hy]

omit hn in
theorem Rigidity.assemblyStep : Rigidity :=
  fun _ _ _ => rigid _ _ _

end OAI.NumberTheory.Transcendence.RZ
