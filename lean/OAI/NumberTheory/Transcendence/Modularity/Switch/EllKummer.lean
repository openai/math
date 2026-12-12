module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Geometry
public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.Deep.Et.LocTower

/-!
# Elliptic Kummer classes

We construct the abelian sheaf represented by E and its Kummer
connecting classes, with compatibility in the coefficient exponent
and Galois covariance.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.Switch.EllKummer

variable (E : EC ℚ)
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open Geometry

/-! ## Abstractions on points -/

abbrev B (i : ℚ →+* R) := (E.map i).Pt

def chg (i : ℚ →+* R) (j : ℚ →+* S) (f : R →+* S) : B E i →+ B E j :=
  (E.map i).mapToPt f (by rw [EC.map_map, Subsingleton.elim (f.comp i) j])

def enc (i : ℚ →+* R) : B E i ≃ E.scheme.X.pt R :=
  Equiv.ofBijective (E.lift i) ⟨E.lift_injective i,fun x => E.lift_surj i x (spQ_point ..)⟩

lemma enc_chg (i : ℚ →+* R) (j : ℚ →+* S) (f : R →+* S) (P) :
    enc E j (chg E i j f P) = (enc E i P).map f := by
  obtain rfl : j = f.comp i := Subsingleton.elim ..
  exact (E.map_lift i P f).symm

lemma dec_map (i : ℚ →+* R) (j : ℚ →+* S) (f : R →+* S) (a) :
    (enc E j).symm (a.map f) = chg E i j f ((enc E i).symm a) := by
  apply (enc E j).injective
  rw [Equiv.apply_symm_apply, enc_chg, Equiv.apply_symm_apply]

variable {X Y : Scheme.{0}}

lemma add (a b : X ⟶ E.scheme.X) :
    ∃ c : X ⟶ E.scheme.X, ∀ {A : Type} [CommRing A] (i : ℚ →+* A) (x : X.pt A),
      enc E i ((enc E i).symm (a.pt x) + (enc E i).symm (b.pt x)) = c.pt x := by
  let g {A : Type} [CommRing A] (x : X.pt A) := (E.scheme.π.pt (a.pt x)).toRingHom
  obtain ⟨c,h⟩ := Scheme.exists_hom_of_pt
    (fun x => enc E (g x) ((enc E (g x)).symm (a.pt x) + (enc E (g x)).symm (b.pt x))) (by
      intro A B _ _ x f
      rw [Scheme.pt.pt_map,Scheme.pt.pt_map,dec_map E (g x),dec_map E (g x),← map_add,
        enc_chg])
  refine ⟨c,fun i x => ?_⟩
  rw [Subsingleton.elim i (g x), h]

lemma enc_neg (i : ℚ →+* R) (P) :
    enc E i (-P) = (-1 : E.End).mor.hom.pt (enc E i P) := by
  simpa using! (-1 : E.End).lift_act i P

lemma enc_mul (n : ℕ) (i : ℚ →+* R) (P) :
    enc E i (n • P) = (n : E.End).mor.hom.pt (enc E i P) := by
  simpa using! (n : E.End).lift_act i P

/-! ## Spreading -/

open OverPoint Spread

section
attribute [local implicit_reducible] WithTop.recTopCoe

variable (x : X.GeomPt) {U : X.EtChart}

private lemma spread (s : X ⟶ Sp ℚ) (a : x.loc ⟶ E.scheme.X) :
    ∃ (V : X.EtChart) (t : x.Lift V.hom) (b : V.left ⟶ E.scheme.X), t.span ≫ b = a := by
  obtain ⟨i⟩ : Nonempty x.LocStage := inferInstance
  obtain ⟨j,hj,_,b,e,_⟩ := (x.locTower.descends_map i.property E.scheme.π
    (x.locProj i ≫ s) a (spQ_hom ..)).exists_stage
  exact ⟨x.locChart ⟨j,hj⟩,x.locLiftAt j,b, by rw [x.span_locLiftAt]; exact e⟩

private lemma spread_eq (t : x.Lift U.hom) (a b : U.left ⟶ E.scheme.X)
    (h : t.span ≫ a = t.span ≫ b) :
    ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ f.left ≫ a = f.left ≫ b := by
  obtain ⟨i,g,rfl⟩ := x.locChart_factor t
  rw [span_res,x.span_locLiftAt,Category.assoc,Category.assoc] at h
  obtain ⟨j,hj,e,h'⟩ := (x.locTower.eventually_map_eq i.property E.scheme.π
    (spQ_hom ..) h).exists_stage
  exact ⟨x.locChart ⟨j,hj⟩, x.locLiftAt j,
    x.locChartMap (show i ≤ (⟨j,hj⟩ : x.LocStage) from e) ≫ g, by
      apply Lift.ext
      exact (Category.assoc _ (x.locTower.map e) g.left).symm.trans
        (congrArg (· ≫ g.left) (x.locLiftAt_map e)),
    (Category.assoc _ _ _).trans (h'.trans (Category.assoc _ _ _).symm)⟩
end

/-! ## Represented sheaf -/

variable {K : Type} [Field K] [CharZero K] (s : X ⟶ Sp K)

def oi (x : X.GeomPt) : K →+* x.O := (s.pt x.locPoint).toRingHom

omit [CharZero K] in
lemma oi_map (x : X.GeomPt) : Sp.map (oi s x) = x.locMap ≫ s :=
  congrArg Scheme.pt.hom (Sp.pt_toRingHom (s.pt x.locPoint))

def qi (x : X.GeomPt) : ℚ →+* x.O := (oi s x).comp (algebraMap ℚ K)

def sheets : Sheets (S := EtSite X) (fun x => B E (qi s x)) where
  Good {U} p := ∃ a : U.left ⟶ E.scheme.X, ∀ x t,
    (enc E (qi s x) (p x t)).hom = t.span ≫ a
  res i _ := by
    rintro ⟨a,ha⟩
    refine ⟨i.left ≫ a,fun x t => (ha x (t.res i)).trans ?_⟩
    rw [span_res,Category.assoc]
  locality h := EtSite.glue_span _ h
  exists_good {x} p := by
    obtain ⟨U,t,a,ha⟩ := spread E x (s ≫ Sp.map (algebraMap ℚ K))
      (enc E (qi s x) p).hom
    refine ⟨U,t,fun y u => (enc E (qi s y)).symm ⟨u.span ≫ a⟩,
      ⟨a,fun y u => by rw [Equiv.apply_symm_apply]⟩,
      (Equiv.symm_apply_eq _).mpr (Scheme.pt.ext ha)⟩

  local_eq := by
    rintro U p q ⟨a,ha⟩ ⟨b,hb⟩ x t e
    obtain ⟨V,u,f,hf,h⟩ := spread_eq E x t a b (by rw [← ha,← hb,e])
    refine ⟨V,u,f,hf,fun y v => (enc E (qi s y)).injective (Scheme.pt.ext ?_)⟩
    change (enc E _ (p y (v.res f))).hom = (enc E _ (q y (v.res f))).hom
    rw [ha,hb,span_res,Category.assoc,Category.assoc,h]

/-- Nearby constant. -/
def cs (x : X.GeomPt) : B E (algebraMap ℚ K) →+ B E (qi s x) :=
  chg E _ _ (oi s x)

lemma global_cs (P) : (sheets E s).Global (fun x => cs E s x P) := by
  intro U
  refine ⟨U.hom ≫ s ≫ (enc E _ P).hom,fun x t => ?_⟩
  dsimp only [cs]
  rw [enc_chg, ← Category.assoc, t.span_fac, ← Category.assoc, ← oi_map]
  rfl

lemma additive : (sheets E s).Additive where
  zero := (show (fun x => cs E s x 0) = (fun _ => 0) from
      funext fun _ => map_zero _) ▸ global_cs E s 0
  neg := by
    rintro U p ⟨a,ha⟩
    refine ⟨a ≫ (-1 : E.End).mor.hom,fun x t => ?_⟩
    rw [enc_neg,← Category.assoc,← ha]
    rfl
  add := by
    rintro U p q ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨c,hc⟩ := add E a b
    refine ⟨c,fun x t => ?_⟩
    apply congrArg Scheme.pt.hom (a₂ := c.pt t.spanPt)
    rw [← hc (qi s x)]
    refine congrArg _ (congrArg₂ (· + ·) ?_ ?_)
    · exact (Equiv.eq_symm_apply _).mpr (Scheme.pt.ext (ha ..))
    · exact (Equiv.eq_symm_apply _).mpr (Scheme.pt.ext (hb ..))

abbrev sheaf : AbSh (EtSite X) where
  stalk x := AddCommGrpCat.of (B E (qi s x))
  sheets := sheets E s
  additive := additive E s

def sect (a : X ⟶ E.scheme.X) : (sheaf E s).Sections :=
  (sheets E s).mkGlobal (fun x => (enc E (qi s x)).symm (a.pt x.locPoint)) (by
    intro U
    refine ⟨U.hom ≫ a,fun x t => ?_⟩
    rw [Equiv.apply_symm_apply,← Category.assoc,t.span_fac]
    rfl)

lemma enc_sect (a : X ⟶ E.scheme.X) (x) (u) :
    (enc E (qi s x) (sect E s a x u)).hom = x.locMap ≫ a :=
  congrArg Scheme.pt.hom (Equiv.apply_symm_apply _ (a.pt x.locPoint))

lemma sec_ext {p q : (sheaf E s).Sections}
    (h : ∀ x u, (enc E (qi s x) (p x u)).hom = (enc E (qi s x) (q x u)).hom) : p = q :=
  Sheets.Hom.ext (funext fun x => funext fun u =>
    (enc E (qi s x)).injective (Scheme.pt.ext (h x u)))

lemma sect_bijective : Function.Bijective (sect E s) := by
  refine ⟨fun a b e => ext_locMap (fun x => ?_), fun t => ?_⟩
  · rw [← enc_sect E s a x (), ← enc_sect E s b x (), e]
  obtain ⟨a,ha⟩ := t.isGlobal (Scheme.EtChart.of (𝟙 X))
  refine ⟨a,sec_ext E s (fun x _ => ?_)⟩
  rw [enc_sect]
  let v : x.Lift (𝟙 X) := ⟨_, Category.comp_id x.hom⟩
  rw [← v.span_fac,Category.comp_id]
  exact (ha x v).symm

lemma enc_chg_hom (f : X ⟶ X) (x : X.GeomPt) (P) :
    (enc E (qi s x) (chg E (qi s (x.push f)) (qi s x) (x.mapO f) P)).hom =
    x.mapLoc f ≫ (enc E _ P).hom := by
  rw [enc_chg, ← spMap_mapO]
  rfl

abbrev pull (f : X ⟶ X) : (sheaf E s).Arrow (sheaf E s) where
  base := EtSite.map f
  app x := chg E (qi s (x.push f)) (qi s x) (x.mapO f)
  map := by
    apply OverSite.from_pull
    intro U V g w p
    obtain ⟨a,ha⟩ := p.good
    refine ⟨g ≫ a,fun x t => (enc_chg_hom E s f x (p _ (t.map w))).trans ?_⟩
    rw [ha, ← Category.assoc, span_map, Category.assoc]

abbrev mlt (n : ℕ) : (sheaf E s).Hom (sheaf E s) :=
  n • AbSh.Hom.id _

lemma mlt_app (n : ℕ) (x) (P) : (mlt E s n).app x P = n • P := by
  rw [mlt,AbSh.Hom.nsmul_app, Pi.smul_apply, AddMonoidHom.smul_apply]
  rfl

def cls (a : X ⟶ E.scheme.X) : (sheaf E s).H 0 := (sheaf E s).hZero (sect E s a)

lemma hz_bij {S : Site} (A : AbSh S) : Function.Bijective A.hZero := A.hZero.bijective

lemma cls_bijective : Function.Bijective (cls E s) :=
  (hz_bij (sheaf E s)).comp (sect_bijective E s)

lemma pull_cls (f : X ⟶ X) (a : X ⟶ E.scheme.X) :
    (pull E s f).H 0 (cls E s a) = cls E s (f ≫ a) := by
  rw [cls,cls,AbSh.Arrow.H_hZero]
  refine congrArg _ (sec_ext E s (fun x _ => (enc_chg_hom E s f x
    (sect E s a (x.push f) ())).trans ?_))
  rw [enc_sect, enc_sect, ← Category.assoc,mapLoc_locMap,Category.assoc]

lemma mlt_cls (n : ℕ) (a : X ⟶ E.scheme.X) :
    (mlt E s n).H 0 (cls E s a) = cls E s (a ≫ (n : E.End).mor.hom) := by
  rw [cls,cls,AbSh.Hom.H_hZero]
  refine congrArg _ (sec_ext E s (fun x u => ?_))
  change (enc E _ ((mlt E s n).app x (sect E s a x u))).hom = _
  rw [mlt_app,enc_mul,enc_sect,← Category.assoc,← enc_sect E s a x u]
  rfl

/-! ## Stalk exactness -/

abbrev ker (E : EC ℚ) (K : Type) [Field K] [CharZero K] (n : ℕ) :=
  (E.map (algebraMap ℚ K)).torsion n

lemma chg_chg (i : ℚ →+* R) (j : ℚ →+* S) (k : ℚ →+* T) (f : R →+* S) (g : S →+* T) (P) :
    chg E j k g (chg E i j f P) = chg E i k (g.comp f) P := by
  apply (enc E k).injective
  rw [enc_chg,enc_chg,enc_chg,Scheme.pt.map_map]

variable {n : ℕ}

section

variable (hn : n ≠ 0) {L : Type} [Field L] (i : ℚ →+* R) (v : R →+* L)
    (hv : IsStrictCenter (Sp.map v default))

include hn

lemma et : Etale (n : E.End).mor.hom :=
  EC.Hom.etale_natCast n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))

include hv

lemma surj [IsAlgClosed L] (P : B E i) : ∃ Q : B E i, n • Q = P := by
  let j := v.comp i
  obtain ⟨U,hU⟩ := (E.map j).nsmul_surjective hn (chg E i j v P)
  have := et E hn
  obtain ⟨l,h,_⟩ := StrictUniqueLift.exists_lift (n : E.End).mor.hom _ hv
    (enc E i P).hom (enc E j U).hom
    (congrArg Scheme.pt.hom ((enc_mul E n j U).symm.trans
      ((congrArg _ hU).trans (enc_chg ..))))
  refine ⟨(enc E i).symm ⟨l⟩,(enc E i).injective ?_⟩

  rw [enc_mul, Equiv.apply_symm_apply]
  exact Scheme.pt.ext h

lemma ker_lt [IsAlgClosed K] (f : K →+* R) (P : B E i) (h : n • P = 0) :
    ∃ Q : ker E K n, chg E (algebraMap ℚ K) i f Q.val = P := by
  let g := algebraMap ℚ K
  let j := (v.comp f).comp g
  obtain ⟨Q,e⟩ := ((E.map g).torMap_bijective (v.comp f) hn).surjective
    (show (E.map j).torsion n from
      ⟨chg E i j v P,show n • chg E i j v P = 0 by rw [← map_nsmul,h,map_zero]⟩)
  have eq : chg E i j v (chg E g i f Q.val) = chg E i j v P := by
    rw [chg_chg]
    exact congrArg Subtype.val e
  have := et E hn
  refine ⟨Q,(enc E i).injective (Scheme.pt.ext (StrictUniqueLift.ext
    (n : E.End).mor.hom _ hv ?_ ?_))⟩
  · change ((n : E.End).mor.hom.pt (enc E i (chg E g i f Q.val))).hom =
      ((n : E.End).mor.hom.pt (enc E i P)).hom
    rw [← enc_mul, ← enc_mul, h, ← map_nsmul, show n • Q.val = 0 from Q.property,map_zero]
  · exact congrArg Scheme.pt.hom ((enc_chg E i j v _).symm.trans
      ((congrArg (enc E j) eq).trans (enc_chg ..)))
end

abbrev inc (n : ℕ) : (AbSh.const (EtSite X) (ker E K n)).Hom (sheaf E s) where
  app x := (cs E s x).comp (ker E K n).subtype
  map := Sheets.map_from_const (fun Q => global_cs E s Q.val)

variable [IsAlgClosed K]

lemma seq (hn : n ≠ 0) : AbSh.ShortExact (inc E s n) (mlt E s n) where
  inj x := by
    have i : Function.Injective (cs E s x) :=
      EC.Pt.mapTo_injective (oi s x).injective rfl
    exact fun _ _ e => Subtype.ext (i e)
  exact x P := by
    rw [mlt_app]
    constructor
    · exact ker_lt E hn (qi s x) x.val x.strict_loc (oi s x) P
    · rintro ⟨Q,rfl⟩
      change n • cs E s x Q.val = 0
      rw [← map_nsmul, show n • Q.val = 0 from Q.property,map_zero]
  surj x P := by
    obtain ⟨Q,h⟩ := surj E hn (qi s x) x.val x.strict_loc P
    exact ⟨Q,(mlt_app ..).trans h⟩

/-! ## Kummer classes -/

def kum (hn : n ≠ 0) (a : X ⟶ E.scheme.X) : (AbSh.const (EtSite X) (ker E K n)).H 1 :=
  (seq E s hn).conn (j := 1) rfl (cls E s a)

lemma kum_zero (hn : n ≠ 0) (a : X ⟶ E.scheme.X) (e : kum E s hn a = 0) :
    ∃ b, b ≫ (n : E.End).mor.hom = a := by
  obtain ⟨x,hx⟩ := ((seq E s hn).les.right (j := 1) rfl _).mp e
  obtain ⟨b,rfl⟩ := (cls_bijective E s).surjective x
  exact ⟨b,(cls_bijective E s).injective ((mlt_cls ..).symm.trans hx)⟩

lemma kum_change {m : ℕ} (r : ℕ) (he : m * r = n) (red : ker E K n →+ ker E K m)
    (h : ∀ P, (red P).val = r • P.val)
    (hn : n ≠ 0) (hm : m ≠ 0) (a : X ⟶ E.scheme.X) :
    (AbSh.Hom.const _ red).H 1 (kum E s hn a) = kum E s hm a := by
  rw [kum,kum, ← (seq E s hn).conn_natural (seq E s hm) _
    (mlt E s r) (.id _)]
  · simp
  · refine AbSh.Hom.ext (funext fun x => AddMonoidHom.ext (fun P => ?_))
    change cs E s x (red P).val = (mlt E s r).app x (cs E s x P.val)
    rw [h,map_nsmul,mlt_app]
  · refine AbSh.Hom.ext (funext fun x => AddMonoidHom.ext (fun P => ?_))
    change (mlt E s m).app x ((mlt E s r).app x P) = (mlt E s n).app x P
    rw [mlt_app,mlt_app,mlt_app, ← mul_smul,he]

omit [IsAlgClosed K] in
lemma pull_cs (f : X ⟶ X) (g : K →+* K) (w : f ≫ s = s ≫ Sp.map g)
    (x : X.GeomPt) (P) :
    (pull E s f).app x (cs E s (x.push f) P) =
      cs E s x (chg E _ _ g P) := by
  have k : (x.mapO f).comp (oi s (x.push f)) = (oi s x).comp g := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp,Sp.map_comp,oi_map,oi_map,spMap_mapO,← Category.assoc,
      mapLoc_locMap,Category.assoc,w,Category.assoc]
  change chg E _ _ _ (chg E _ _ (oi s (x.push f)) P) =
    chg E _ _ (oi s x) (chg E _ _ g P)
  rw [chg_chg,k,chg_chg]

lemma kum_gal (f : X ⟶ X) (g : K →+* K) (w : f ≫ s = s ≫ Sp.map g)
    (red : ker E K n →+ ker E K n) (h : ∀ P, (red P).val = chg E _ _ g P.val)
    (hn : n ≠ 0) (a : X ⟶ E.scheme.X) :
    (AbSh.Arrow.const (EtSite.map f) red).H 1 (kum E s hn a) = kum E s hn (f ≫ a) := by
  have base := (Geom.comp_id (EtSite.map f)).trans (Geom.id_comp _).symm
  rw [kum,kum, ← (seq E s hn).conn_arrow (seq E s hn) _
    (pull E s f) (pull E s f)]
  · rw [pull_cls]
  · apply AbSh.Arrow.ext base
    intro x
    refine heq_of_eq (AddMonoidHom.ext (fun P => ?_))
    exact (congrArg (cs E s x) (h P)).trans (pull_cs E s f g w ..).symm
  · apply AbSh.Arrow.ext base
    intro x
    refine heq_of_eq (AddMonoidHom.ext (fun P => ?_))
    let P' : (sheaf E s).stalk ((pull E s f).base.pt x) := P
    change (mlt E s n).app x ((pull E s f).app x P') =
      (pull E s f).app x ((mlt E s n).app _ P')
    rw [mlt_app, mlt_app, map_nsmul]

end OAI.NumberTheory.Transcendence.Modularity.Switch.EllKummer
