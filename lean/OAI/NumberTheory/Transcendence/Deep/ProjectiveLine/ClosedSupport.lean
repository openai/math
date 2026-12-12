module

import OAI.NumberTheory.Transcendence.Geo.Point.Section
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Slice
public import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
public import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient
public import OAI.NumberTheory.Transcendence.Geo.Betti.Zigzag

/-!
# Supported sections and pairing descent

Étale sheaves. For a closed immersion `d`, restrict a complex `B` of
sheaves to the closed subscheme and push back up, calling the result
`clip d B`. This is a quotient. We give tools to identify derived
sections with the derived sections downstairs. Given a pairing
`A ⊗ B → C`, and global cocycle of `A` supported on the closed
subscheme, we construct a natural pairing

`T ⊗ clip d B → C`

where `T` is a constant singleton complex. Consequences:
`stokes` (a support identity even for products of cochains) and
`lift_product` (an existence theorem for transfer).
Together these drive homotopy invariance and smooth base change.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.CxSh

universe u v

variable {X D Y E : Scheme.{0}}

attribute [local irreducible] CxSh.god Arrow.rg

open EtSite (map)

section
variable (d : D ⟶ X) (B : CxSh.{_,u} (EtSite X))

abbrev clip := (map d).pushCx ((map d).pullCx B)

def toClip : B.Hom (clip d B) :=
  (map d).adjoint ((map d).pullCxArrow B) rfl

lemma counit_toClip :
    ((map d).counitCx _).comp (toClip d B).arrow = (map d).pullCxArrow B :=
  (map d).counit_adjoint _ _

variable [IsClosedImmersion d] [EtIntegralBC.{u}]

lemma bijective_toClip (p : X.GeomPt) (hp : p.center ∈ Set.range d) (i) :
    Function.Bijective (((toClip d B).app p).f i) := by
  obtain ⟨q,rfl⟩ : ∃ q : D.GeomPt, q.push d = p := by
    obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced p.hom d (by
      rintro _ ⟨x,rfl⟩; rwa [Subsingleton.elim x default])
    exact ⟨_, (⟨g,hg⟩ : p.Lift d).push_up⟩
  have hi : (((map d).counitCx _).comp (toClip d B).arrow).IsPull := by
    rw [counit_toClip]
    exact (map d).isPull_pullCxArrow B
  exact ((EtIntegralBC.counit_closed d _ q i).of_comp_iff' _).mp (hi q i)

lemma surjective_toClip (p : X.GeomPt) (i) :
    Function.Surjective (((toClip d B).app p).f i) := by
  by_cases hp : p.center ∈ Set.range d
  · exact (bijective_toClip d B p hp i).2
  · intro x
    exact ⟨0,(EtIntegralBC.outside d _ hp i).elim _ _⟩

variable {B}

lemma viaClip (hb : B.BoundedBelow)
    {T : CxSh (EtSite D)} (q : B.Arrow T) (e : q.base = EtSite.map d) (hq : q.Qiso) :
    ∃ r : (clip d B).Arrow T, r.base = EtSite.map d ∧ r.comp (toClip d B).arrow = q ∧ r.rg.Qiso := by
  rcases q with ⟨f,a,h⟩
  change f = _ at e
  subst f
  let α : ((map d).pullCx B).Hom T := ⟨a,h⟩
  refine ⟨α.arrow.comp ((map d).counitCx _), Geom.comp_id _, ?_, ?_⟩
  · rw [Arrow.comp_assoc, counit_toClip]
    exact Arrow.ext (Geom.comp_id _) fun _ => by rfl
  · have hb' : ((map d).pullCx B).BoundedBelow := hb.imp fun _ ht _ => ht _
    rw [Arrow.rg_comp, Hom.rg_arrow]
    exact Hom.Qiso.rg (show α.Qiso from hq) |>.comp <|
      (map d).counit_rg_qiso_of_pushToR hb' (EtIntegralBC.pushToR _ hb')

end

lemma Arrow.cancel_surj {S : Site} {T : Site} {A : CxSh S} {B : CxSh S} {C : CxSh T}
    (q : A.Hom B) (hq : ∀ p i, Function.Surjective ((q.app p).f i))
    {a b : B.Arrow C} (h : a.comp q.arrow = b.comp q.arrow) : a = b := by
  rcases a with ⟨f,a,ha⟩
  rcases b with ⟨g,b,hb⟩
  have e : (Geom.id S).comp f = (Geom.id S).comp g := congrArg base h
  rw [Geom.id_comp, Geom.id_comp] at e
  subst g
  refine ext rfl (fun p => heq_of_eq (Cx.Hom.ext ?_))
  intro i x
  obtain ⟨y,rfl⟩ := hq _ _ x
  exact congrArg (fun k => k.f i y) (eq_of_heq (congr_heq_app h p))

section

variable (d : D ⟶ X) (e : E ⟶ Y)
    {B : CxSh.{_,u} (EtSite X)} {B' : CxSh.{_,v} (EtSite Y)}

lemma clip_map (b : B.Arrow B') (g : Geom (EtSite E) (EtSite D))
    (w : b.base.comp (map e) = (map d).comp g) :
    ∃ l : (clip d B).Arrow (clip e B'),
      l.comp (toClip d B).arrow = (toClip e B').arrow.comp b := by
  let v := ((map e).pullCxArrow B').comp b
  let h := (map d).isPull_pullCxArrow B
  refine ⟨(h.factor v g w).push _ _ _ w, (map e).intoPush_ext ?_ ?_⟩
  · exact (Geom.id_comp b.base).trans (Geom.comp_id _).symm
  · rw [← Arrow.comp_assoc, Arrow.counit_push, Arrow.comp_assoc, counit_toClip,
      Arrow.IsPull.factor_comp]
    symm
    rw [← Arrow.comp_assoc, counit_toClip]

variable [IsClosedImmersion d] [IsClosedImmersion e]
    [EtIntegralBC.{u}] [EtIntegralBC.{v}]

lemma clip_map_qiso (b : B.Arrow B') (hb : B.BoundedBelow) (hb' : B'.BoundedBelow)
    {T : CxSh (EtSite D)} {T' : CxSh (EtSite E)}
    (q : B.Arrow T) (eq : q.base = EtSite.map d) (hq : q.Qiso)
    (q' : B'.Arrow T') (eq' : q'.base = map e) (hq' : q'.Qiso)
    (k : T.Arrow T') (sq : k.comp q = q'.comp b) (hk : k.rg.Qiso) :
    ∃ l : (clip d B).Arrow (clip e B'),
      l.comp (toClip d B).arrow = (toClip e B').arrow.comp b ∧ l.rg.Qiso := by
  obtain ⟨l,le⟩ := clip_map d e b k.base (by
    rw [← eq, ← eq']
    exact congrArg Arrow.base sq.symm)
  obtain ⟨r, -, er, hr⟩ := viaClip d hb q eq hq
  obtain ⟨r', -, er', hr'⟩ := viaClip e hb' q' eq' hq'
  have w : r'.comp l = k.comp r := Arrow.cancel_surj _ (surjective_toClip d B) (by
    rw [Arrow.comp_assoc, Arrow.comp_assoc, er, sq, le, ← Arrow.comp_assoc, er'])
  refine ⟨l, le, hr'.cancel_left ?_⟩
  rw [← Arrow.rg_comp, w, Arrow.rg_comp]
  exact hk.comp hr

end

/-! ## Sections with support -/

section

variable {A : CxSh (EtSite X)} {B : CxSh (EtSite Y)} {i : ℤ}

/-- A global section vanishes on the indicated set at stalk level. -/
def Vanishes (Z : Set X) (x : A.globalCx.E i) : Prop :=
  ∀ p : X.GeomPt, p.center ∈ Z → (A.constCounit.app p).f i x = 0

abbrev Supported (Z : Set X) := Vanishes (A := A) (i := i) Zᶜ

namespace Vanishes
variable {Z : Set X} {x : A.globalCx.E i}

lemma sub {y : A.globalCx.E i} (hx : Vanishes Z x) (hy : Vanishes Z y) :
    Vanishes Z (x - y) := by
  intro p hp
  rw [map_sub, hx p hp, hy p hp, sub_self]

lemma mono (hx : Vanishes Z x) {Z' : Set X} (h : Z' ⊆ Z) : Vanishes Z' x :=
  fun p hp => hx p (h hp)

lemma map (hx : Vanishes Z x) (a : A.Arrow B)
    {Z' : Set Y} (h : ∀ p : Y.GeomPt, p.center ∈ Z' →
      (show X.GeomPt from a.base p).center ∈ Z) :
    Vanishes Z' (a.global.f i x) := by
  intro p hp
  change (a.app p).f i ((A.constCounit.app _).f i x) = 0
  rw [hx _ (h p hp), map_zero]

lemma global_zero (f : Y ⟶ X) (hx : Vanishes (Set.range f) x)
    (a : A.Arrow B) (e : a.base = EtSite.map f) :
    a.global.f i x = 0 :=
  section_ext fun p _ => hx.map a (Z' := Set.univ)
    (by rw [e]; exact fun p _ => ⟨p.center,rfl⟩) p trivial

end Vanishes

lemma vanishes_etale (f : Y ⟶ X) [Etale f] {x : A.globalCx.E i}
    (a : A.Arrow B) (e : a.base = map f) (ha : a.IsPull) (h : a.global.f i x = 0) :
    Vanishes (Set.range f) x := by
  intro p hp
  obtain ⟨q,rfl⟩ : ∃ q : Y.GeomPt, a.base q = p := by
    obtain ⟨t⟩ := (p.nonempty_lift_iff f).mpr hp
    rw [e]
    exact ⟨_, t.push_up⟩
  apply (ha q i).1
  rw [map_zero]
  exact (congrArg ((B.constCounit.app q).f i) h).trans (map_zero _)

lemma vanishes_etale_rg (f : Y ⟶ X) [Etale f] {x : A.Rsections.E i}
    (a : A.Arrow B) (e : a.base = map f) (ha : a.IsPull) (h : a.rg.f i x = 0) :
    Vanishes (Set.range f) x :=
  vanishes_etale f a.god e (ha.god_etale f e) (by rwa [Arrow.rg] at h)

lemma Vanishes.toClip_zero (d : D ⟶ X) [IsClosedImmersion d]
    [EtIntegralBC.{u}] {C : CxSh.{_,u} (EtSite X)}
    {x : C.globalCx.E i} (hx : Vanishes (Set.range d) x) :
    (toClip d C).arrow.global.f i x = 0 := by
  refine section_ext fun p _ => ?_
  by_cases hp : (show X.GeomPt from p).center ∈ Set.range d
  · change ((toClip d C).app p).f i ((C.constCounit.app p).f i x) = 0
    rw [hx p hp, map_zero]
  · exact (EtIntegralBC.outside d _ hp i).elim _ _

lemma exists_supported_cycle (Z : Set X) (j : Y ⟶ X) [IsOpenImmersion j]
    (hZ : Zᶜ ⊆ Set.range j)
    (a : A.Arrow B) (e : a.base = map j) (ha : a.IsPull)
    (x : A.Rsections.H i) (h : a.rg.H i x = 0) :
    ∃ u : A.Rsections.E i,
      A.Rsections.Cycle u ∧ A.Rsections.cl u = x ∧ Supported Z u := by
  obtain ⟨u, hu, rfl⟩ := Cx.cl_surj x
  rw [a.rg.H_cl hu, Cx.cl_eq_zero (hu.map _)] at h
  have k : (i-1)+1=i := sub_add_cancel _ _
  obtain ⟨b,hb⟩ := h.exists_d_eq k
  obtain ⟨v,rfl⟩ := ha.rg_surjective_open j e _ b
  rw [a.rg.comm] at hb
  refine ⟨u - A.Rsections.d k v, hu.sub (Cx.cycle_d _ _), ?_,
    (vanishes_etale_rg j a e ha ?_).mono hZ⟩
  · rw [Cx.cl_sub hu (Cx.cycle_d _ _), Cx.cl_d, sub_zero]
  · rw [map_sub, hb, sub_self]

end

/-! ## Pairing descent -/

lemma Pairing.exists_clip
    {A : CxSh (EtSite X)} {B : CxSh.{_,u} (EtSite X)} {C : CxSh (EtSite X)}
    (P : Pairing A B C)
    (d : D ⟶ X) [IsClosedImmersion d] [EtIntegralBC.{u}]
    (hout : ∀ p : X.GeomPt, p.center ∉ Set.range d →
      ∀ {i j k : ℤ} (h : i+j=k) x y, (P.app p).f h x y = 0) :
    ∃ Q : Pairing A (clip d B) C, P.Maps Q (.id _) (toClip d B) (.id _) := by
  have (p : X.GeomPt) : ∃ q : Cx.Pairing (A.stalk p) ((clip d B).stalk p) (C.stalk p),
      ∀ {i j k : ℤ} (h : i+j=k) x y,
        (P.app p).f h x y = q.f h x (((toClip d B).app p).f j y) := by
    by_cases hp : p.center ∈ Set.range d
    · exact ⟨(P.app p).pre (.id _) (((toClip d B).app p).inverse (bijective_toClip d B p hp)),
        fun h x y => (congrArg ((P.app p).f h x) (Cx.Hom.inverse_f_apply _ _ y)).symm⟩
    · exact ⟨(P.app p).pre (.id _) 0, fun h x y => (hout p hp h x y).trans (hout p hp h x _).symm⟩
  choose q hq using this
  refine ⟨⟨q, ?_⟩, fun p _ _ _ h => hq p h⟩
  intro i j k h
  apply Sheets.Map₂.of_surjective (.id _) (fun _ => Function.surjective_id)
    ((toClip d B).map j) (fun p => surjective_toClip d B p j)
  simpa only [← hq] using P.map h

/-! ## A singleton complex representing global cocycles -/

namespace CycleSphere

variable {S : Site} {T : Site} {A : CxSh S} {A' : CxSh T}
variable {i : ℤ} {x : A.globalCx.E i}

abbrev obj (S : Site) (i : ℤ) := CxSh.const S (Cx.single i ℤ)

def point (S : Site) (i : ℤ) : (obj S i).globalCx.E i :=
  (Betti.coeffSection _ _).f i (Cx.single.mk i 1)

lemma cycle (S : Site) (i : ℤ) : (obj S i).globalCx.Cycle (point S i) :=
  (Cx.single.cycle _).map _

abbrev arrow (f : Geom T S) (i : ℤ) : (obj S i).Arrow (obj T i) :=
  .const f (.id _)

lemma arrow_point (f : Geom T S) (i : ℤ) :
    (arrow f i).global.f i (point S i) = point T i := rfl

variable (hx : A.globalCx.Cycle x)

def cocycle : Cx.single i ℤ ⟶ₖ A.globalCx :=
  Cx.single.desc (.mk' (fun n => n • x) (fun _ _ => add_zsmul _ _ _)) (fun n => hx.zsmul n)

def send : (obj S i).Hom A :=
  A.constCounit.comp (.const S (cocycle hx))

lemma cocycle_mk (n : ℤ) : (cocycle hx).f i (Cx.single.mk i n) = n • x := by
  let g : ℤ →+ A.globalCx.E i := .mk' (fun z => z • x) (fun _ _ => add_zsmul _ _ _)
  have hg (z : ℤ) : A.globalCx.Cycle (g z) := hx.zsmul z
  exact congrArg (fun u : (Cx.single i ℤ).E i →+ A.globalCx.E i => u (Cx.single.mk i n))
    (Cx.single.desc_f g hg)

lemma send_point : (send hx).arrow.global.f i (point S i) = x :=
  show (cocycle hx).f i (Cx.single.mk i 1) = x by rw [cocycle_mk, one_smul]

lemma send_zero (p : S.pt) (hp : (A.constCounit.app p).f i x = 0) :
    (send hx).app p = 0 := by
  refine Cx.single.desc_ext (fun n => ?_)
  change (A.constCounit.app p).f i ((cocycle hx).f i (Cx.single.mk i n)) = 0
  rw [cocycle_mk, map_zsmul, hp, smul_zero]

lemma send_map (a : A.Arrow A') (p : T.pt) :
    (a.app p).comp ((send hx).app _) = (send (hx.map a.global)).app p := by
  refine Cx.single.desc_ext (fun n => ?_)
  change (a.app p).f i ((A.constCounit.app _).f i ((cocycle hx).f i _)) =
    (A'.constCounit.app p).f i ((cocycle (hx.map a.global)).f i (Cx.single.mk i n))
  rw [cocycle_mk, cocycle_mk, map_zsmul, map_zsmul, map_zsmul]
  rfl

end CycleSphere

namespace Pairing

open CycleSphere

variable {A : CxSh (EtSite X)} {B : CxSh.{_,u} (EtSite X)} {C : CxSh (EtSite X)}
variable {A' : CxSh (EtSite Y)} {B' : CxSh.{_,v} (EtSite Y)} {C' : CxSh (EtSite Y)}
variable {i : ℤ} {x : A.globalCx.E i}

def ClipPair (P : Pairing A B C) (hx : A.globalCx.Cycle x)
    {d : D ⟶ X} (Q : Pairing (obj (EtSite X) i) (clip d B) C) : Prop :=
  (P.pre (send hx) (.id _)).Maps Q (.id _) (toClip d B) (.id _)

lemma exists_clipPair (P : Pairing A B C)
    (d : D ⟶ X) [IsClosedImmersion d] [EtIntegralBC.{u}]
    (hx : A.globalCx.Cycle x) (hs : Supported (Set.range d) x) :
    ∃ Q, ClipPair P hx (d := d) Q := by
  refine exists_clip _ d ?_
  intro p hp k l m h y z
  change (P.app p).f h (((send hx).app p).f k y) z = 0
  rw [send_zero hx p (hs p hp)]
  exact congrArg (fun f => f z) (map_zero ((P.app p).f h))

variable {d : D ⟶ X} {e : E ⟶ Y}
    {P : Pairing A B C} {P' : Pairing A' B' C'}
    {Q : Pairing (obj (EtSite X) i) (clip d B) C}
    {Q' : Pairing (obj (EtSite Y) i) (clip e B') C'}
    {hx : A.globalCx.Cycle x}

lemma ClipPair.global (h : ClipPair P hx Q)
    {j k : ℤ} (u : i+j=k) (y : B.globalCx.E j) :
    P.global.f u x y = Q.global.f u (point _ i) ((toClip d B).arrow.global.f j y) := by
  rw [← send_point hx]
  exact (show Maps _ _ _ _ _ from h).arrow.global u (point _ i) y

lemma ClipPair.maps [IsClosedImmersion d] [EtIntegralBC.{u}] (h : ClipPair P hx Q)
    {a b c} (m : P.MapsArrow P' a b c)
    (h' : ClipPair P' (hx.map a.global) Q')
    {w : (clip d B).Arrow (clip e B')}
    (sq : w.comp (toClip d B).arrow = (toClip e B').arrow.comp b) :
    Q.MapsArrow Q' (arrow c.base i) w c := by
  have hw : w.base = c.base :=
    ((Geom.id_comp _).symm.trans (congrArg Arrow.base sq)).trans
      ((Geom.comp_id _).trans m.right)
  rcases a with ⟨f₁,a,ha⟩
  rcases b with ⟨f₂,b,hb⟩
  rcases w with ⟨f₃,w,hwa⟩
  obtain rfl : f₁ = c.base := m.left
  obtain rfl : f₂ = c.base := m.right
  obtain rfl : f₃ = c.base := hw
  refine ⟨rfl,rfl,?_⟩
  intro p j k l v s t
  change _ = (Q'.app p).f v s ((w p).f k t)
  obtain ⟨y,rfl⟩ := surjective_toClip d B _ k t
  have ew : (w p).f k (((toClip d B).app _).f k y) =
      ((toClip e B').app p).f k ((b p).f k y) :=
    congrArg (fun f => f.f k y) (eq_of_heq (Arrow.congr_heq_app sq p))
  rw [ew]
  refine (congrArg ((c.app p).f l) (h _ v s y).symm).trans
    (Eq.trans (m.app p v (((send hx).app _).f j s) y)
      (Eq.trans ?_ (h' p v s ((b p).f k y))))
  exact congrArg (fun f => (P'.app p).f v (f.f j s) ((b p).f k y))
    (send_map hx (⟨_,a,ha⟩ : A.Arrow A') p)

end Pairing

/-! ## Support formulas -/

section
variable {S : Site} {T : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S}
    {A' : CxSh T} {i j k : ℤ}

/-- Class in derived sections from a global cocycle. -/
def globalClass (x : A.globalCx.E i) : A.Rsections.H i :=
  A.intoRsections.H i (A.globalCx.cl x)

lemma Arrow.globalClass_map (a : A.Arrow A') {x} (hx : A.globalCx.Cycle (i := i) x) :
    a.rg.H i (globalClass x) = globalClass (a.global.f i x) := by
  rw [globalClass, globalClass, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← a.intoRsections, Cx.Hom.comp_H, AddMonoidHom.comp_apply, a.global.H_cl hx]

lemma Pairing.globalClass_pair (P : Pairing A B C)
    (h : i+j=k) {x : A.globalCx.E i} {y : B.globalCx.E j}
    (hx : A.globalCx.Cycle x) (hy : B.globalCx.Cycle y) :
    globalClass (P.global.f h x y) = P.rg.H h (globalClass x) (globalClass y) := by
  rw [globalClass, ← P.global.H_cl h hx hy]
  exact P.maps_intoRsections.H h _ _

lemma Arrow.Qiso.god_of_bounded {a : A.Arrow A'} (ha : a.Qiso)
    (h : A.BoundedBelow) (h' : A'.BoundedBelow) : a.god.Qiso := by
  refine (A.augment_qiso h).arrow.cancel_right ?_
  rw [← a.augment]
  exact (A'.augment_qiso h').arrow.comp ha

end

open CycleSphere

variable {A : CxSh (EtSite X)} {B : CxSh.{_,u} (EtSite X)} {C : CxSh (EtSite X)}
variable {i j k : ℤ}

lemma Vanishes.cycle_rg (d : D ⟶ X) {l : ℤ} {g : j+1=l} {y : B.Rsections.E j}
    (hy : Vanishes (Set.range d) (B.Rsections.d g y))
    {T : CxSh (EtSite D)} (q : B.Arrow T) (eq : q.base = EtSite.map d) :
    T.Rsections.Cycle (q.rg.f j y) := by
  rw [Cx.cycle_iff g, q.rg.comm, Arrow.rg]
  exact hy.global_zero d _ eq

/-- Product with a supported cycle. The second input can be a cochain,
closed only at the locus supporting the first factor. If the resulting
restricted class has a lift, we can compute the product using the lift.
-/
theorem Pairing.stokes (P : Pairing A.god B.god C.god) (h : i+j=k)
    (hb : B.BoundedBelow) (hc : C.BoundedBelow)
    (d : D ⟶ X) [IsClosedImmersion d] [EtIntegralBC.{max 1 u}]
    {x : A.Rsections.E i} (hx : A.Rsections.Cycle x) (hs : Supported (Set.range d) x)
    {l : ℤ} {g : j+1=l} {y : B.Rsections.E j}
    (hy : Vanishes (Set.range d) (B.Rsections.d g y))
    {T : CxSh (EtSite D)} (q : B.Arrow T) (eq : q.base = EtSite.map d) (hq : q.Qiso)
    (ht : T.BoundedBelow) (z : B.Rsections.H j)
    (hz : q.rg.H j z = T.Rsections.cl (q.rg.f j y)) :
    C.Rsections.Cycle (P.global.f h x y) ∧
      C.Rsections.cl (P.global.f h x y) = P.global.H h (A.Rsections.cl x) z := by
  obtain ⟨w, hw, rfl⟩ := Cx.cl_surj z
  obtain ⟨Q, hQ⟩ := P.exists_clipPair d hx hs
  obtain ⟨r, -, er, hr⟩ := viaClip d hb.god q.god eq (hq.god_of_bounded hb ht)
  let π := (toClip d B.god).arrow.global
  have ew := hw.map π
  have ey : (clip d B.god).globalCx.Cycle (π.f j y) := by
    rw [Cx.cycle_iff g, π.comm]
    exact hy.toClip_zero d
  have ww : r.global.comp π = q.rg := by rw [Arrow.rg, ← er, Arrow.global_comp]
  have eqn : globalClass (π.f j y) = globalClass (π.f j w) := by
    apply (hr j).1
    rw [r.globalClass_map ey, r.globalClass_map ew, globalClass, globalClass]
    rw [q.rg.H_cl hw, ← ww] at hz
    exact congrArg _ hz.symm
  rw [P.global.H_cl h hx hw, hQ.global, hQ.global]
  refine ⟨Q.global.cycle h (CycleSphere.cycle _ _) ey, (C.god_intoRsections_qiso hc k).1 ?_⟩
  exact (Q.globalClass_pair h (CycleSphere.cycle _ _) ey).trans
    ((congrArg _ eqn).trans (Q.globalClass_pair h (CycleSphere.cycle _ _) ew).symm)

theorem Pairing.stokes_right (P : Pairing B.god A.god C.god) (h : j+i=k)
    (hb : B.BoundedBelow) (hc : C.BoundedBelow)
    (d : D ⟶ X) [IsClosedImmersion d] [EtIntegralBC.{max 1 u}]
    {x : A.Rsections.E i} (hx : A.Rsections.Cycle x) (hs : Supported (Set.range d) x)
    {l : ℤ} {g : j+1=l} {y : B.Rsections.E j}
    (hy : Vanishes (Set.range d) (B.Rsections.d g y))
    {T : CxSh (EtSite D)} (q : B.Arrow T) (eq : q.base = EtSite.map d) (hq : q.Qiso)
    (ht : T.BoundedBelow) (z : B.Rsections.H j)
    (hz : q.rg.H j z = T.Rsections.cl (q.rg.f j y)) :
    C.Rsections.Cycle (P.global.f h y x) ∧
      C.Rsections.cl (P.global.f h y x) = P.global.H h z (A.Rsections.cl x) := by
  obtain ⟨h₁,h₂⟩ := P.flip.stokes ((add_comm i j).trans h) hb hc d hx hs hy q eq hq ht z hz
  rw [← P.global.flip_flip, Cx.Pairing.flip_H_apply, Cx.Pairing.flip_f_apply]
  exact ⟨h₁.zsmul _, (Cx.cl_zsmul _ h₁).trans (congrArg _ h₂)⟩

lemma Arrow.god_rg_into {S : Site} {T : Site} {F : CxSh S} {G : CxSh T}
    (f : F.Arrow G) :
    G.god.intoRsections.comp f.rg = f.god.rg.comp F.god.intoRsections := by
  rw [← f.god.intoRsections, Arrow.rg]

variable {A' : CxSh (EtSite Y)} {B' : CxSh.{_,v} (EtSite Y)} {C' : CxSh (EtSite Y)}

/-- Lifting a product. If the second coefficient arrow becomes invertible on
cohomology over suitable closed subschemes supporting the first factor,
we can lift. The restriction arrows `q` and `q'` can be literal pullback,
or merely quasi-isomorphisms over the closed immersions. -/
theorem Pairing.MapsArrow.lift_product
    {P : Pairing A B C} {P' : Pairing A' B' C'}
    {a b c} (m : P.MapsArrow P' a b c)
    (hb : B.BoundedBelow) (hc : C.BoundedBelow)
    (hb' : B'.BoundedBelow) (hc' : C'.BoundedBelow)
    (d : D ⟶ X) [IsClosedImmersion d] [EtIntegralBC.{max 1 u}]
    (e : E ⟶ Y) [IsClosedImmersion e] [EtIntegralBC.{max 1 v}]
    (he : ∀ p : Y.GeomPt, p.center ∉ Set.range e →
      (show X.GeomPt from a.base p).center ∉ Set.range d)
    {T : CxSh (EtSite D)} {T' : CxSh (EtSite E)}
    (q : B.Arrow T) (eq : q.base = EtSite.map d) (hq : q.Qiso)
    (q' : B'.Arrow T') (eq' : q'.base = EtSite.map e) (hq' : q'.Qiso)
    (ht : T.BoundedBelow) (ht' : T'.BoundedBelow)
    (g : T.Arrow T') (sq : g.comp q = q'.comp b) (hg : g.rg.Qiso)
    (h : i+j=k) {x : A.Rsections.E i} (hx : A.Rsections.Cycle x)
    (hs : Supported (Set.range d) x) (y : B'.Rsections.H j) :
    ∃ w, c.rg.H k w = P'.rg.H h (a.rg.H i (A.Rsections.cl x)) y := by
  have hg' : g.god.rg.Qiso := by
    apply (T.god_intoRsections_qiso ht).cancel_right
    rw [← g.god_rg_into]
    exact (T'.god_intoRsections_qiso ht').comp hg
  obtain ⟨l,el,hl⟩ := clip_map_qiso d e b.god hb.god hb'.god
    q.god eq (hq.god_of_bounded hb ht) q'.god eq' (hq'.god_of_bounded hb' ht')
    g.god (by rw [← Arrow.god_comp, sq, Arrow.god_comp]) hg'
  obtain ⟨Q,hQ⟩ := P.god.exists_clipPair d hx hs
  obtain ⟨Q',hQ'⟩ := P'.god.exists_clipPair e (hx.map a.god.global) (hs.map a.god he)
  have mm := hQ.maps m.god hQ' el
  obtain ⟨v,hv,rfl⟩ := Cx.cl_surj y
  let π := (toClip e B'.god).arrow.global
  obtain ⟨z,hz⟩ := (hl j).2 (globalClass (π.f j v))
  obtain ⟨w,hw⟩ := (C.god_intoRsections_qiso hc k).2
    (Q.rg.H h (globalClass (point _ i)) z)
  refine ⟨w, (C'.god_intoRsections_qiso hc' k).1 ?_⟩
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, c.god_rg_into, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, hw, mm.rg.H, hz, Arrow.globalClass_map _ (CycleSphere.cycle _ _),
    arrow_point, ← Q'.globalClass_pair _ (CycleSphere.cycle _ _) (hv.map π)]
  rw [a.rg.H_cl hx, P'.rg.H_cl h (hx.map a.rg) hv, Arrow.rg]
  exact congrArg globalClass (hQ'.global h v).symm

end OAI.NumberTheory.Transcendence.CxSh
