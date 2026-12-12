module

public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Acyclic
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushCart
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Excision to local tubes

We use/detect acyclicity via strict-local base change. Main theorem
`Et.LocalSituation.excision`: if f:U→Z (both over X) is étale-cohomologically
acyclic outside a finite set of closed points in X with strictly local
residue fields, the fiber of the global pullback on étale cochains is
computed just as well over the strict-local schemes at these points.
The conclusion is bijectivity of the map on fiber cohomology.

On X we use the fiber of the comparison morphism from Rpush to Rpush.
At points outside the finite support, this morphism is a qiso by base
change and acyclicity; on the support, base change identifies stalks
with the local cochain computation. We spell out why the literal maps
on global cochain fibers give the result.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Function (Bijective)
open CxSh

variable {X Y : Scheme.{0}}

attribute [local irreducible] Cx.Hom.H CxSh.god

variable {I : Type*}

private lemma bijH {D : Cx} {E : I → Cx} (f : ∀ i, D ⟶ₖ E i)
    (hf : ∀ k, Bijective (fun s i => (f i).f k s)) (k : ℤ) :
    Bijective (fun x i => (f i).H k x) := by
  constructor
  · intro x y e
    obtain ⟨s, hs, hs'⟩ := Cx.cl_surj (x - y)
    rw [← sub_eq_zero, ← hs', Cx.cl_eq_zero hs]
    have hi (i) : (E i).Bdry ((f i).f k s) := by
      rw [← Cx.cl_eq_zero (hs.map _), ← Cx.Hom.H_cl _ hs, hs', map_sub,
        sub_eq_zero]
      exact congrFun e i
    choose t ht using hi
    obtain ⟨t, rfl⟩ := (hf _).2 t
    exact ⟨t, (hf k).1 (funext fun i => ((f i).comm _ t).symm.trans (ht i))⟩
  · intro y
    choose s hs e using fun i => Cx.cl_surj (y i)
    obtain ⟨s, rfl⟩ := (hf k).2 s
    have cs : D.Cycle s := (hf _).1 (funext fun i => ((f i).comm _ s).symm.trans
      ((hs i).trans (map_zero _).symm))
    exact ⟨D.cl s, funext fun i => ((f i).H_cl cs).trans (e i)⟩

namespace Et

universe u
variable (x : I → X.GeomPt)

/-- A collection of points identifying a closed tuft. -/
public structure ClosedCluster : Prop where
  inj : Function.Injective (fun i => (x i).center)
  closed (i) : IsClosed ({(x i).center} : Set X)
  witness : ∃ (D : Scheme.{0}) (j : D ⟶ X), IsClosedImmersion j ∧ IsTuft D ∧
    Set.range (fun i => (x i).center) = Set.range j

variable {x}

public lemma ClosedCluster.bij_eval [Finite I] [EtIntegralBC.{u}]
    (hx : ClosedCluster x)
    {A : CxSh.{_,u} (EtSite X)} (bd : A.BoundedBelow) (hA : A.intoRsections.Qiso)
    (out : ∀ p : X.GeomPt, p.center ∉ Set.range (fun i => (x i).center) →
      (A.stalk p).Acyclic)
    (k : ℤ) : Bijective (fun s i => (A.globalEval (x i)).H k s) := by
  obtain ⟨D,j,hj,ht,e⟩ := hx.witness
  choose y hy using show ∀ i, ∃ y : D.GeomPt, y.push j = x i from by
    intro i
    obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced (x i).hom j
      (by rintro _ ⟨t,rfl⟩; rw [← e, OverPoint.hom_apply]; exact ⟨_, rfl⟩)
    exact ⟨_, (⟨g,hg⟩ : (x i).Lift j).push_up⟩
  replace hy : x = (fun i => (y i).push j) := (funext hy).symm
  subst x
  have byc : Set.BijOn (fun i => (y i).center) Set.univ (closedPoints D) := by
    refine ⟨?_, fun _ _ _ _ h => hx.inj (congrArg j h), ?_⟩
    · intro i _
      change IsClosed _
      exact j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
        (by rw [Set.image_singleton]; exact hx.closed i)
    · intro d _
      obtain ⟨i,hi⟩ := e.ge (Set.mem_range_self (f := j) d)
      exact ⟨i,trivial,j.injective hi⟩
  let B := (EtSite.map j).pullCx A
  let a := (EtSite.map j).pullCxArrow A
  have bd' : B.BoundedBelow := bd.imp fun _ h _ => h _
  have rg := a.rg_qiso_of_closed_support j rfl bd'
    (fun _ => Cx.Hom.qiso_id) (by rwa [← e])
  have glob : a.global.Qiso :=
    (show B.intoRsections.Qiso from tuft_qiso (B.augment_qiso bd')).cancel_left
      ((a.intoRsections).symm ▸ rg.comp hA)
  refine (show (fun s i => (A.globalEval ((y i).push j)).H k s) =
    (fun s i => (B.globalEval (y i)).H k s) ∘ a.global.H k from ?_).symm ▸
      (bijH _ (fun _ => tuft_finite y byc) k).comp (glob k)
  funext s i
  exact congrArg (fun f => f s) (Cx.Hom.comp_H (B.globalEval (y i)) a.global k)

end Et

public lemma CxSh.skySplit_fiber {S : Site} {A B : CxSh S} (u : A.Hom B) (k : ℤ)
    (ha : (A.term k).SkySplit) (hb : (B.term (k-1)).SkySplit) :
    ((fiber u).term k).SkySplit := by
  let E := (fiber u).term k
  let i : E.Hom (A.term k) := ⟨fun _ => AddMonoidHom.fst .., Sheets.map_fst ..⟩
  let j : E.Hom (B.term (k-1)) := ⟨fun _ => AddMonoidHom.snd .., Sheets.map_snd ..⟩
  obtain ⟨r,hr⟩ := ha; obtain ⟨s,hs⟩ := hb
  let a := r.comp i.sky
  let b := s.comp j.sky
  refine ⟨⟨fun p => (a.app p).prod (b.app p), a.map.pair b.map⟩,
    AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x => Prod.ext ?_ ?_)⟩
  · change (a.comp E.coact).app p x = _
    rw [show a.comp E.coact = i by
      rw [show a = _ from rfl, AbSh.Hom.comp_assoc, ← i.coact,
        ← AbSh.Hom.comp_assoc, hr]; rfl]
    rfl
  · change (b.comp E.coact).app p x = _
    rw [show b.comp E.coact = j by
      rw [show b = _ from rfl, AbSh.Hom.comp_assoc, ← j.coact,
        ← AbSh.Hom.comp_assoc, hs]; rfl]
    rfl

namespace Et

open EtSite (map cart)
universe u
variable (A : Type u) [AddCommGroup A]

@[expose] public section

/-- Setup for excision along a closed set of X: f : U → Z over X. -/
structure LocalSituation (X : Scheme.{0}) where
  Z : Scheme.{0}
  U : Scheme.{0}
  z : Z ⟶ X
  u : U ⟶ X
  f : U ⟶ Z
  sq : f ≫ z = u

namespace LocalSituation

structure Hom (T : LocalSituation Y) (S : LocalSituation X) where
  a : T.Z ⟶ S.Z
  b : T.U ⟶ S.U
  w : T.f ≫ a = b ≫ S.f

variable (S : LocalSituation X) {T : LocalSituation Y}

/-- Fiber complex. -/
abbrev fib := Cx.fiber (pull A S.f)

variable {S}

lemma Hom.square (c : T.Hom S) :
    (pull A T.f).comp (pull A c.a) = (pull A c.b).comp (pull A S.f) := by
  rw [← pull_comp, ← pull_comp, c.w]

abbrev Hom.restriction (c : T.Hom S) : S.fib A ⟶ₖ T.fib A :=
  Cx.fiber.map _ _ (c.square A)

structure Hom.Cut (c : T.Hom S) (j : Y ⟶ X) : Prop where
  z : IsPullback c.a T.z S.z j
  u : IsPullback c.b T.u S.u j

lemma Hom.Cut.pb {c : T.Hom S} {j} (h : c.Cut j) :
    IsPullback c.b T.f S.f c.a :=
  IsPullback.of_bot (by rw [S.sq,T.sq]; exact h.u) c.w.symm h.z

/-- A base-changed diagram at the strict localization. -/
structure Tail (S : LocalSituation X) (p : X.GeomPt) where
  T : LocalSituation p.loc
  c : T.Hom S
  cut : c.Cut p.locMap

/-- Tail with specified U-model. -/
abbrev Tail.ofU (S : LocalSituation X) (p : X.GeomPt) {V : Scheme.{0}}
    {b : V ⟶ S.U} {u : V ⟶ p.loc} (h : IsPullback b u S.u p.locMap) : S.Tail p where
  T :=
    { Z := pullback S.z p.locMap
      U := V
      z := pullback.snd _ _
      u := u
      f := pullback.lift (b ≫ S.f) u (by rw [Category.assoc,S.sq,h.w])
      sq := pullback.lift_snd .. }
  c := ⟨pullback.fst _ _, b, pullback.lift_fst ..⟩
  cut := ⟨IsPullback.of_hasPullback .., h⟩

lemma Tail.nonempty (S : LocalSituation X) (p : X.GeomPt) : Nonempty (S.Tail p) :=
  ⟨.ofU _ _ (IsPullback.of_hasPullback ..)⟩

lemma Tail.lift {p : X.GeomPt} {q : Y.GeomPt} (r : S.Tail p) (s : T.Tail q)
    (g : T.Hom S) (j : q.loc ⟶ p.loc)
    (hj : s.c.a ≫ g.a ≫ S.z = s.T.z ≫ j ≫ p.locMap)
    (b : s.T.U ⟶ r.T.U)
    (hb : s.c.b ≫ g.b = b ≫ r.c.b)
    (hu : b ≫ r.T.u = s.T.u ≫ j) :
    ∃ g' : s.T.Hom r.T, s.c.a ≫ g.a = g'.a ≫ r.c.a ∧ g'.b = b := by
  refine ⟨⟨r.cut.z.lift (s.c.a ≫ g.a) (s.T.z ≫ j) (by simpa using hj), b, ?_⟩,
    (r.cut.z.lift_fst ..).symm,rfl⟩
  apply r.cut.z.hom_ext
  · rw [Category.assoc, Category.assoc b, r.cut.z.lift_fst, r.c.w,
      ← Category.assoc, s.c.w, Category.assoc, g.w,
      ← Category.assoc, hb, Category.assoc]
  · rw [Category.assoc, Category.assoc b, r.cut.z.lift_snd, r.T.sq,
      ← Category.assoc, s.T.sq, hu]

end LocalSituation

end

namespace LocalSituation

section
variable (S : LocalSituation X)

lemma pushSq : map S.u = (map S.z).comp (coeffArrow A S.f).base := by
  rw [← S.sq, EtSite.map_comp]; rfl

def bar : ((map S.z).Rpush (coeff A S.Z)).Hom ((map S.u).Rpush (coeff A S.U)) :=
  (coeffArrow A S.f).RpushOver (S.pushSq A)

lemma cochainPush :
    (S.bar A).arrow.global.comp ((map S.z).globalToPush (coeff A S.Z).god) =
      ((map S.u).globalToPush (coeff A S.U).god).comp (pull A S.f) := by
  rw [bar, Arrow.RpushOver_arrow]
  exact (coeffArrow A S.f).god.globalToPush ((Geom.id_comp _).trans (S.pushSq A))

lemma stalkPush (p : X.GeomPt) :
    ((S.bar A).app p).comp ((map S.z).toStalk (coeff A S.Z) p) =
      ((map S.u).toStalk (coeff A S.U) p).comp (pull A S.f) := by
  -- Could use Arrow.toStalk; avoid rewriting through app dependent codomain.
  rw [Geom.toStalk, Geom.pushToStalk, Geom.toStalk, Geom.pushToStalk,
    Cx.Hom.comp_assoc _ _ (pull A S.f), ← S.cochainPush A]
  rfl

def localize (p : X.GeomPt) : S.fib A ⟶ₖ Cx.fiber ((S.bar A).app p) :=
  Cx.fiber.map _ _ (S.stalkPush A p)

lemma localize_qiso (p : X.GeomPt) (hp : IsStrictCenter p.center) :
    (S.localize A p).Qiso :=
  Cx.fiber.qiso_map _ (Geom.toStalk_qiso _ _ hp.etCenter)
    (Geom.toStalk_qiso _ _ hp.etCenter)

lemma bij_localize [Finite I] [EtIntegralBC.{max 1 u}] {x : I → X.GeomPt}
    (hx : ClosedCluster x)
    (out : ∀ p : X.GeomPt, p.center ∉ Set.range (fun i => (x i).center) →
      ((S.bar A).app p).Qiso) (k : ℤ) :
    Bijective (fun s i => (S.localize A (x i)).H k s) := by
  let E := CxSh.fiber (S.bar A)
  have bd : E.BoundedBelow := ((coeff_isGE A _).boundedBelow.Rpush _).fiber
    ((coeff_isGE A _).boundedBelow.Rpush _)
  have sec := E.intoRsections_qiso bd (fun i =>
    (skySplit_fiber _ i (skySplit_Rpush ..) (skySplit_Rpush ..)).exactOn _)
  let e : S.fib A ⟶ₖ E.globalCx :=
    (fiber.pack (S.bar A) _).comp (Cx.fiber.map _ _ (S.cochainPush A))
  have qe : e.Qiso := (fiber.qiso_pack _ _).comp (Cx.fiber.qiso_map _
    (Geom.globalToPush_qiso _ _) (Geom.globalToPush_qiso _ _))
  have eval := hx.bij_eval bd sec (fun p hp => Cx.fiber.acyclic_iff.mpr (out p hp)) k
  have eq : (fun s i => (S.localize A (x i)).H k s) =
      (fun s i => (E.globalEval (x i)).H k s) ∘ e.H k :=
    funext fun s => funext fun i =>
      DFunLike.congr_fun (Cx.Hom.comp_H (E.globalEval (x i)) e k) s
  exact eq.symm ▸ eval.comp (qe k)

end

variable {S : LocalSituation X} {T : LocalSituation Y}

section

variable {j : Y ⟶ X} {c : T.Hom S} (hc : c.Cut j)

abbrev zbc (hc : c.Cut j) := (coeffArrow A c.a).Rpush _ _ _ (cart hc.z)
abbrev ubc (hc : c.Cut j) := (coeffArrow A c.b).Rpush _ _ _ (cart hc.u)

lemma bcSquare :
    (T.bar A).arrow.comp (zbc A hc) = (ubc A hc).comp (S.bar A).arrow := by
  unfold zbc ubc
  rw [bar, bar, Arrow.RpushOver_arrow, Arrow.RpushOver_arrow, Arrow.Rpush_comp, Arrow.Rpush_comp]
  exact Arrow.Rpush_congr (by rw [← coeffArrow_comp, ← coeffArrow_comp, c.w])
    (by rw [Geom.id_comp, Geom.comp_id]) _ _

lemma appSquare (q : Y.GeomPt) :
    ((T.bar A).app q).comp ((zbc A hc).app q) =
      ((ubc A hc).app q).comp ((S.bar A).app (map j q)) :=
  Arrow.congr_appAt (bcSquare A hc) (q := q) (h := rfl) (h' := rfl)

variable [EtLocalBC.{u}] [QuasiCompact S.z] [QuasiSeparated S.z]
  [QuasiCompact S.u] [QuasiSeparated S.u] [StrictUniqueLift j]

include hc in
lemma comparison (q : Y.GeomPt) (p : X.GeomPt) (e : map j q = p) :
    ∃ g : Cx.fiber ((S.bar A).app p) ⟶ₖ Cx.fiber ((T.bar A).app q),
      g.Qiso ∧ g.comp (S.localize A p) = (T.localize A q).comp (c.restriction A) := by
  subst p
  refine ⟨Cx.fiber.map _ _ (appSquare A hc q), Cx.fiber.qiso_map _ ?_ ?_, ?_⟩
  · exact (EtLocalBC.bc hc.z (coeff_isGE A _).boundedBelow).arrow
      _ rfl (coeffArrow_isPull A _) q
  · exact (EtLocalBC.bc hc.u (coeff_isGE A _).boundedBelow).arrow
      _ rfl (coeffArrow_isPull A _) q
  · rw [localize, localize, Hom.restriction, Cx.fiber.map_comp, Cx.fiber.map_comp]
    congr 1
    · exact Arrow.toStalk ..
    · exact Arrow.toStalk ..

end

variable (S : LocalSituation X) [EtLocalBC.{u}] [QuasiCompact S.z] [QuasiSeparated S.z]
  [QuasiCompact S.u] [QuasiSeparated S.u]
  [QuasiCompact S.f] [QuasiSeparated S.f]
  {x : I → X.GeomPt} (hx : ClosedCluster x)
  (out : ∀ r : S.Z.GeomPt, S.z r.center ∉ Set.range (fun i => (x i).center) →
    AcyclicAt A S.f r)
include hx out

lemma outside (p : X.GeomPt) (hp : p.center ∉ Set.range (fun i => (x i).center)) :
    ((S.bar A).app p).Qiso := by
  obtain ⟨w⟩ := Tail.nonempty S p
  have h : Acyclic A w.T.f := by
    have := StrictUniqueLift.base_change w.cut.z.flip
    intro r
    apply (acyclicAt_sul A w.cut.pb r).mpr
    apply out
    rintro ⟨i, hi⟩
    have spec := (p.strict_loc.specializes (w.T.z r.center)).map p.locMap.continuous
    rw [← Scheme.Hom.comp_apply, ← w.cut.z.w, Scheme.Hom.comp_apply] at spec
    have e : p.locMap p.locPt.center = p.center := congrArg OverPoint.center p.push_locPt
    rw [e] at spec
    exact hp ⟨i,(spec.mem_closed (hx.closed i) hi.symm).symm⟩
  obtain ⟨_,hg,-⟩ := comparison A w.cut p.locPt p p.push_locPt
  rw [← Cx.fiber.acyclic_iff, hg.acyclic_iff,
    ← (w.T.localize_qiso A p.locPt p.strict_loc).acyclic_iff]
  exact Cx.fiber.acyclic_iff.mpr h.qiso

/-- Excision for the fibers. -/
public theorem excision [Finite I] [EtIntegralBC.{max 1 u}]
    (w : ∀ i, S.Tail (x i)) (k : ℤ) :
    Bijective (fun s i => ((w i).c.restriction A).H k s) := by
  choose g hg e using fun i => comparison A (w i).cut _ _ (x i).push_locPt
  have R := Function.Bijective.piMap fun i =>
    (w i).T.localize_qiso A _ (x i).strict_loc k
  apply (R.of_comp_iff' _).mp
  convert (Function.Bijective.piMap fun i => hg i k).comp
    (S.bij_localize A hx (S.outside A hx out) k) using 1
  funext s i
  have he := congrArg (fun f => Cx.Hom.H f k) (e i).symm
  simp only [Cx.Hom.comp_H] at he
  exact DFunLike.congr_fun he s

end LocalSituation
end Et
end OAI.NumberTheory.Transcendence

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Et.LocalSituation

variable {X Y : Scheme.{0}} {I J : Type*} {S : LocalSituation X} {T : LocalSituation Y}
  {x : I → X.GeomPt} {y : J → Y.GeomPt}
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

attribute [local irreducible] Cx.Hom.H Et.pull Et.post

/-- Restriction to tail cohomology. -/
def localPull (A : Type*) [AddCommGroup A]
    (w : ∀ i, S.Tail (x i)) (n : ℤ) :
    cohom A S.U n →+ (∀ i, cohom A (w i).T.U n) :=
  AddMonoidHom.pi fun i => (Et.pull A (w i).c.b).H n

/-- Property obtained from excision when z integral. -/
structure Localizes (A : Type*) [AddCommGroup A] (w : ∀ i, S.Tail (x i)) : Prop where
  bij (m : ℤ) : Function.Bijective (fun v i => ((w i).c.restriction A).H m v)
  van (i : I) {m : ℤ} : m ≠ 0 → Subsingleton (cohom A (w i).T.Z m)

universe u

lemma localizes [EtLocalBC.{u}] [EtIntegralBC.{max 1 u}] [Finite I]
    (A : Type u) [AddCommGroup A] (hx : ClosedCluster x)
    [IsIntegralHom S.z] [QuasiCompact S.f] [QuasiSeparated S.f]
    (out : ∀ r : S.Z.GeomPt, S.z r.center ∉ Set.range (fun i => (x i).center) →
      AcyclicAt A S.f r)
    (w : ∀ i, S.Tail (x i)) : Localizes A w where
  bij := by
    have : QuasiCompact S.u := by rw [← S.sq]; infer_instance
    have : QuasiSeparated S.u := by rw [← S.sq]; infer_instance
    exact S.excision A hx out w
  van i m hm := by
    have : IsIntegralHom (w i).T.z :=
      MorphismProperty.of_isPullback (P := @IsIntegralHom) (w i).cut.z inferInstance
    have := IsTuft.of_integral (w i).T.z (x i).strict_loc
    exact cohom_tuft A hm

namespace Localizes

variable {w : ∀ i, S.Tail (x i)} (h : Localizes A w) {n m : ℤ}

/-- From U-locals to fiber cohomology via LES and excision. -/
def gap (h : Localizes A w) (e : n + 1 = m) :
    (∀ i, cohom A (w i).T.U n) →+ (S.fib A).H m :=
  (AddEquiv.ofBijective
    (AddMonoidHom.pi fun i => ((w i).c.restriction A).H m)
    (h.bij m)).symm.toAddMonoidHom.comp
    (AddMonoidHom.pi fun i => (Cx.fiber.δ _ e).comp (Pi.evalAddMonoidHom _ i))

include h

lemma gap_eval (e : n + 1 = m) (v) (i) :
    ((w i).c.restriction A).H m (h.gap e v) = Cx.fiber.δ (pull A (w i).T.f) e (v i) :=
  congrFun ((AddEquiv.ofBijective
    (AddMonoidHom.pi fun i => ((w i).c.restriction A).H m)
    (h.bij m)).apply_symm_apply (fun i => Cx.fiber.δ (pull A (w i).T.f) e (v i))) i

lemma gap_injective (e : n + 1 = m) (hn : n ≠ 0) :
    Function.Injective (h.gap e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext i
  obtain ⟨s, hs⟩ := ((Cx.fiber.les (pull A (w i).T.f)).right e (v i)).mp
    (by rw [← gap_eval h, hv, map_zero])
  rw [← hs, (h.van i hn).elim s 0, map_zero]
  rfl

lemma gap_surjective (e : n + 1 = m) (hm : m ≠ 0) :
    Function.Surjective (h.gap e) := by
  intro s
  choose v hv using fun i =>
    ((Cx.fiber.les (pull A (w i).T.f)).left e (((w i).c.restriction A).H m s)).mp
      ((h.van i hm).elim ..)
  exact ⟨v, (h.bij m).1 (funext fun i => (gap_eval ..).trans (hv i))⟩

lemma gap_localPull (e : n + 1 = m) (s) :
    h.gap e (localPull A w n s) = Cx.fiber.δ (pull A S.f) e s :=
  (h.bij m).1 (funext fun i => (gap_eval ..).trans (Cx.fiber.naturality
    _ _ ((w i).c.square A) e s))

/-- Connecting map from local cohomology to cohomology upstairs. -/
def boundary (h : Localizes A w) (e : n + 1 = m) :
    (∀ i, cohom A (w i).T.U n) →+ cohom A S.Z m :=
  ((Cx.fiber.π (pull A S.f)).H m).comp (h.gap e)

lemma exact_left (e : n + 1 = m) (hm : m ≠ 0) :
    Function.Exact (h.boundary e) ((pull A S.f).H m) := by
  intro x
  rw [(Cx.fiber.les _).mid m x]
  exact ((h.gap_surjective e hm).range_comp _).symm ▸ Iff.rfl

lemma exact_mid (hn : n ≠ 0) :
    Function.Exact ((pull A S.f).H n) (localPull A w n) := by
  intro x
  rw [← (h.gap_injective rfl hn).eq_iff, gap_localPull, map_zero]
  exact (Cx.fiber.les _).right rfl x

lemma exact_right (e : n + 1 = m) (hn : n ≠ 0) :
    Function.Exact (localPull A w n) (h.boundary e) := by
  intro v
  rw [boundary, AddMonoidHom.comp_apply, (Cx.fiber.les _).left e]
  exact exists_congr fun x => by rw [← gap_localPull h, (h.gap_injective e hn).eq_iff]

lemma naturality
    {w' : ∀ i, T.Tail (y i)} (h' : Localizes B w') (e : n + 1 = m)
    (a : cochain A S.Z ⟶ₖ cochain B T.Z)
    (b : cochain A S.U ⟶ₖ cochain B T.U)
    (sq : (pull B T.f).comp a = b.comp (pull A S.f))
    (v : ∀ i, cohom A (w i).T.U n) (v' : ∀ j, cohom B (w' j).T.U n)
    (tails : ∀ j, ∃ i, ∃ a' : cochain A (w i).T.Z ⟶ₖ cochain B (w' j).T.Z,
      ∃ b' : cochain A (w i).T.U ⟶ₖ cochain B (w' j).T.U,
        (pull B (w' j).T.f).comp a' = b'.comp (pull A (w i).T.f) ∧
        (pull B (w' j).c.a).comp a = a'.comp (pull A (w i).c.a) ∧
        (pull B (w' j).c.b).comp b = b'.comp (pull A (w i).c.b) ∧
        b'.H n (v i) = v' j) :
    a.H m (h.boundary e v) = h'.boundary e v' := by
  have eq : (Cx.fiber.map a b sq).H m (h.gap e v) = h'.gap e v' := by
    refine (h'.bij m).1 (funext fun j => ?_)
    obtain ⟨i,a',b',sq',ha,hb,hv⟩ := tails j
    have hcomp :
        ((w' j).c.restriction B).comp (Cx.fiber.map a b sq) =
          (Cx.fiber.map a' b' sq').comp ((w i).c.restriction A) := by
      simp only [Hom.restriction, Cx.fiber.map_comp, ha, hb]
    dsimp only
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, hcomp, Cx.Hom.comp_H,
      AddMonoidHom.comp_apply, gap_eval, gap_eval, ← Cx.fiber.naturality, hv]
  rw [boundary, boundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← eq,
    ← AddMonoidHom.comp_apply ((Cx.fiber.π (pull B T.f)).H m), ← Cx.Hom.comp_H,
    Cx.fiber.π_map, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

lemma post_boundary (h' : Localizes B w) (e : n + 1 = m) (g : A →+ B) (v) :
    (post _ g).H m (h.boundary e v) =
      h'.boundary e (fun i => (post _ g).H n (v i)) :=
  h.naturality h' e _ _ (post_pull ..).symm _ _ fun i =>
    ⟨i, post _ g, post _ g, (post_pull ..).symm, (post_pull ..).symm,
      (post_pull ..).symm, rfl⟩

lemma pull_boundary
    {w' : ∀ i, T.Tail (y i)} (h' : Localizes A w') (e : n + 1 = m) (g : T.Hom S)
    (v : ∀ i, cohom A (w i).T.U n) (v' : ∀ j, cohom A (w' j).T.U n)
    (tails : ∀ j, ∃ (i : I) (g' : (w' j).T.Hom (w i).T),
      (w' j).c.a ≫ g.a = g'.a ≫ (w i).c.a ∧
      (w' j).c.b ≫ g.b = g'.b ≫ (w i).c.b ∧
      (pull A g'.b).H n (v i) = v' j) :
    (pull A g.a).H m (h.boundary e v) = h'.boundary e v' := by
  apply h.naturality h' e _ _ (g.square A)
  intro j
  obtain ⟨i,g',ha,hb,hv⟩ := tails j
  exact ⟨i,_,_,g'.square A,
    by rw [← pull_comp, ha, pull_comp],
    by rw [← pull_comp, hb, pull_comp], hv⟩

end Localizes
end OAI.NumberTheory.Transcendence.Et.LocalSituation
