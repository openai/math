module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Val
public import OAI.NumberTheory.Transcendence.Deep.TraySh.BaseChart
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar

/-!
# Charts for constants of period evaluations

Constant period maps as charts (`PM.constChart`) and their naturality.

These charts will supply compatible maps from base trays in period
evaluation.

* A PD base map into the constant tray (`basicMap` gives one case)
  then composes with the constant chart to a map into the period
  coefficients. `source_pre` calculates its residue action.
  `Reduces` is an elementary reduction criterion used here: that a
  period-ring element reduces to the image of a given constant. E.g.
  `Reduces.τ_roots` for series variables evaluated on a root system.
* Given a ground ring which is strict/unramified (including p-adic
  integers), a chart into the period coefficients exists even without
  Fontaine constants chosen; `strictChart`. This uses uniqueness of
  unramified lifts on stalks to verify regularity of the chart in
  `liftStrictSh`. It is characterized by `strictChart_source` and
  `strict_unique`. When the ground ring maps to chosen Fontaine
  constants we have `constChart_strict`. Compatibility with
  transitions, Frobenius, etc., is also provided.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.PM

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ)
variable {R A : Type} [CommRing R] [CommRing A] [FontaineBase p R] [FontaineBase p A]
variable {B C : Type*} [CommRing B] [CommRing C]

/-! ## Basic maps -/

/-- Any ring map into the ring of the constant tray, as a map of trays. -/
def basicMap (f : B →+* PD p R s.len n) : (PDBase.basic B).tray.Hom (cTray p s n R) :=
  Tray.basicLift ((equiv p (trivialInput R) s n).toRingHom.comp f) (fun _ => rfl)

lemma basicMap_f (f : B →+* PD p R s.len n) : (basicMap p s n f).f = f := rfl

lemma eq_basicMap (f : B →+* PD p R s.len n)
    (t : (PDBase.basic B).tray.Hom (cTray p s n R)) (h : t.f = f) :
    t = basicMap p s n f :=
  Tray.basic_ext (DFunLike.congr_fun h)

/-! ## Residue criterion -/

/-- A constant in the period ring reduces to the given value of R. -/
def Reduces (x : PD p R s.len n) (r : R) : Prop :=
  reduce p (trivialInput R) s n x = (anchor p (trivialInput R) s n).ring r

namespace Reduces

variable {p s n}

lemma of {a : Ainf p R} {r} (h : Ainf.θmod n a = Red.of (p^n) R r) :
    Reduces p s n (PD.of s.len n a) r :=
  anchor_extends p (trivialInput R) s n r a h

lemma fine {L : ℕ∞} (hl : 0 < L) (x : PD p R L n) (r) :
    Reduces p (.fine L) n x r ↔ PD.θmod hl n x = Red.of (p^n) R r :=
  reduce_eq_anchor p (trivialInput R) L n hl x r

lemma coarse (hn : 0 < (n : ℕ∞)) (x : PD p R ⊤ n) (r) :
    Reduces p .coarse n x r ↔ PD.θ₀ (by simp) hn x = Red.of p R r :=
  coarse_reduce_eq_anchor p (trivialInput R) n hn x r

lemma τ_reduces (x : R) :
    Reduces p s n (τ p R s.len n x) (x ^ (p ^ n)) :=
  reduce_τ p (trivialInput R) s n x

lemma τ_roots (x : ℕ → R) (h : ∀ i, x (i+1)^p = x i) :
    Reduces p s n (τ p R s.len n (x n)) (x 0) := by
  have t (i) : x i ^ (p ^ i) = x 0 := by induction i <;> simp_all [pow_succ', pow_mul]
  exact t n ▸ τ_reduces _

lemma ringHom (f : B →+* PD p R s.len n) (σ : B →+* R) :
    (∀ b, Reduces p s n (f b) (σ b)) ↔
      (reduce p (trivialInput R) s n).comp f = (anchor p (trivialInput R) s n).ring.comp σ :=
  ⟨fun h => RingHom.ext h, DFunLike.congr_fun⟩

end Reduces

/-! ## Compatibility diagrams on constants -/

lemma basicMap_pre (f : B →+* PD p R s.len n) (i : C →+* B) :
    (basicMap p s n f).comp (Tray.basicMap i) = basicMap p s n (f.comp i) :=
  eq_basicMap p s n _ _ rfl

lemma map_basicMap (f : B →+* PD p R s.len n) (g : R →+* A) :
    (cMap p s n g).comp (basicMap p s n f) =
      basicMap p s n ((PD.map p s.len n g).comp f) :=
  eq_basicMap p s n _ _ rfl

variable {s n} in
lemma lower_basicMap (f : B →+* PD p R s.len n) {t : Cut} {m : ℕ}
    (k : t ≤ s) (h : m ≤ n) :
    (cLower p R k h).comp (basicMap p s n f) =
      basicMap p t m ((PD.lower (Cut.len_mono k) (by exact_mod_cast h)).comp f) :=
  eq_basicMap p t m _ _ rfl

lemma φ_basicMap (f : B →+* PD p R ⊤ n) :
    (cφ p n R).comp (basicMap p .coarse n f) =
      basicMap p .coarse n (PD.φ.comp f) :=
  eq_basicMap p .coarse n _ _ rfl

/-! ## Constant charts -/

variable {I J : Type*} [Category* I] [Category* J]
variable {G H : J ⥤ PairScheme} [Admissible p G] [Admissible p H]
variable (u : ValBase G R)

section
attribute [local irreducible] tray

/-- Chart form of the constant period map. -/
def constChart : TrayCoeffs.Chart (cTray p s n R) (vCoeffs p s n G) :=
  (TrayCoeffs.Chart.mapEquiv (.id _)).symm (constMap p s n u (.id _))

lemma constChart_stalk (i q) :
    ((constChart p s n u).app i).stalk q =
      mapConst p s n (Q := (input (G.obj i)).stalk q)
        (show R →+* _ from ValSite.smallConst (u.π i) q) :=
  Tray.Hom.comp_id (((constMap p s n u (.id _)).app i).app q)

lemma constChart_map {S : Sites J} (g : (valSites.pre G).Map S) :
    (constChart p s n u).toMapOver g = constMap p s n u g :=
  TrayCoeffs.Map.ext (funext fun i => TraySh.Map.ext fun q => constChart_stalk p s n u i q)

lemma reindex_constChart (F : I ⥤ J) :
    (constChart p s n u).reindex F = constChart p s n (u.reindex F) := rfl

lemma constChart_natural (η : G ⟶ H) (v : ValBase H A) (σ : A →+* R)
    (w : v.pull η = u.pre σ) :
    (constChart p s n v).post (pull p s n η) = (constChart p s n u).pre (cMap p s n σ) :=
  (TrayCoeffs.Chart.const (valSites.pre H) (cTray p s n A)).post_congr
    (u := (pull p s n η).comp (constMap p s n v (.id _)))
    (v := (constMap p s n u (.id _)).comp
      (TrayCoeffs.constMap (valSites.preMap η) (cMap p s n σ)))
    (constMap_natural p s n u (.id _) η v (.id _) σ (valSites.preMap η) w (by simp))

lemma constChart_pre (σ : A →+* R) :
    constChart p s n (u.pre σ) = (constChart p s n u).pre (cMap p s n σ) :=
  congrArg ((TrayCoeffs.Chart.mapEquiv (.id _)).symm)
    (constMap_pre p s n u (.id _) σ)

variable {s n} in
lemma lower_constChart {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (constChart p s n u).post (lowerMap p G k h) =
      (constChart p t m u).pre (cLower p R k h) :=
  congrArg ((TrayCoeffs.Chart.mapEquiv (.id _)).symm)
    (lower_constMap p u (.id _) k h)

lemma φ_constChart :
    (constChart p .coarse n u).post (φMap p n G) =
      (constChart p .coarse n u).pre (cφ p n R) :=
  congrArg ((TrayCoeffs.Chart.mapEquiv (.id _)).symm)
    (φ_constMap p n u (.id _))

end

lemma units_ext {Q : PLRing} (h : Q.log.IsLog)
    {a b : (Prelog.units B).bundle.Hom Q} (e : ∀ x, a.ring x = b.ring x) : a = b :=
  PLRing.Hom.ext (RingHom.ext e)
    (MonoidHom.ext fun x =>
      h.inj (by rw [a.comm]; exact (show Bˣ from x).isUnit.map a.ring)
            (by rw [a.comm, b.comm, e]))

universe v
variable {P : PLRing.{v,v}} {d : PDBase P} {W : Type} [CommRing W]

lemma source_point {Q : PLRing.{0,0}} [FontaineBase p Q.A] [PMRoots p Q.log]
    (b : d.tray.Hom (cTray p s n R)) (f : R →+* Q.A)
    (x : P.A) (r : R) (h : Reduces p s n (b.f x) r) :
    let w := (mapConst p s n (Q := Q) f).comp b
    (tray p Q s n).red0 ((w.src.comp d.src).ring x) =
      (anchor p Q s n).ring (f r) := by
  exact (map_reduce p s n (P := trivialInput R)
    (Prelog.trivHom Q.log f).bundle (b.f x)).symm.trans
    ((congrArg _ h).trans
      (PLRing.Hom.congr_ring (map_anchor p s n (P := trivialInput R)
        (Prelog.trivHom Q.log f).bundle) r))

/-- Compatibility criterion for a base map through the constant tray.
After a change of base on the unit-source chart, the composite to residue
agrees with the small-scale base-ring action followed by the anchor.
This form also works when the chart map factors through a finite
coefficient ring even though the valuation-site base has characteristic zero. -/
lemma source_pre (b : d.tray.Hom (cTray p s n R))
    (i : (Prelog.units W).bundle.Hom P) (σ : W →+* R)
    (h : ∀ a, Reduces p s n (b.f (i.ring a)) (σ a)) :
    ((((constChart p s n u).pre b).source.post (vCoeffs p s n G).red).pre i) =
      (u.pre σ).chart.post (anchorMap p s n G) := by
  rw [ValBase.pre_chart]
  refine PLRingCoeffs.Chart.ext (funext fun j =>
    PLRingSh.Chart.ext (funext fun q =>
      units_ext (tray p ((input (G.obj j)).stalk q) s n).res_isLog (fun a => ?_)))
  exact source_point p s n (Q := (input (G.obj j)).stalk q)
    b (ValSite.smallConst (u.π j) q) (i.ring a) (σ a) (h a)

lemma source_basic (f : W →+* PD p R s.len n) (σ : W →+* R)
    (h : ∀ a, Reduces p s n (f a) (σ a)) :
    ((constChart p s n u).pre (basicMap p s n f)).source.post (vCoeffs p s n G).red =
      (u.pre σ).chart.post (anchorMap p s n G) :=
  source_pre p s n u (basicMap p s n f) (.id _) σ h

/-! ## Unramified charts -/

open PDBase (basic)

section

variable [StrictBase p B]

lemma strict_ext {T : Tray} (ht : Whole (p : T.deg0))
    {a b : (basic B).tray.Hom T}
    (h : a.res.comp (basic B).drop = b.res.comp (basic B).drop) :
    a = b := by
  rw [PDBase.res_drop, PDBase.res_drop] at h
  let f : B →+* T.deg0 := (a.src.comp (basic B).src).ring
  let g : B →+* T.deg0 := (b.src.comp (basic B).src).ring
  have e (x : B) : f x - g x ∈ T.J := T.red_eq.mp (PLRing.Hom.congr_ring h x)
  exact Tray.basic_ext fun x =>
    congrArg GA.Piece.val (StrictBase.ext_pd ht T.pd e x)

variable {p s n}

lemma strict_chart_ext {S : Sites J} {D : TrayCoeffs S}
    (hd : ∀ i q, Fits p s n ((D.obj i).stalk q))
    {a b : TrayCoeffs.Chart (basic B).tray D}
    (h : a.source.post D.red = b.source.post D.red) : a = b := by
  rw [← a.res_drop, ← b.res_drop] at h
  exact TrayCoeffs.Chart.ext (funext fun i => TraySh.Chart.ext (funext fun q =>
    strict_ext p (hd i q).whole0
      (PLRingSh.Chart.congr_stalk (PLRingCoeffs.Chart.congr_app h i) q)))

section

variable {S : Site} {D : TraySh S}
    (hd : ∀ q, Fits p s n (D.stalk q))
    (c : PLRingSh.Chart (Prelog.units B).bundle D.res)
    (a : ∀ q, (basic B).tray.Hom (D.stalk q))
    (h : ∀ q, (a q).res.comp (basic B).drop = c.stalk q)

/-- Lift an unramified chart using local maps. Their compatibility
with the sheets is forced by rigidity on maps from the strict base. -/
def liftStrictSh : TraySh.Chart (basic B).tray D :=
  (TraySh.Chart.mapEquiv (.id S)).symm
    (.ofCoact a fun q => strict_ext p (fits_germs D.stalk hd q).whole0
      (TraySh.res_coact_over
        ((TraySh.constResInv S (basic B).tray).pre (.const _ (basic B).drop))
        c.toMap a h q))

lemma liftStrictSh_stalk (q) : (liftStrictSh hd c a h).stalk q = a q := rfl

end

section

variable {S : Sites J} {D : TrayCoeffs S}
    (hd : ∀ i q, Fits p s n ((D.obj i).stalk q))
    (c : PLRingCoeffs.Chart (Prelog.units B).bundle D.res)
    (a : ∀ i q, (basic B).tray.Hom ((D.obj i).stalk q))
    (h : ∀ i q, (a i q).res.comp (basic B).drop = (c.app i).stalk q)

def liftStrict : TrayCoeffs.Chart (basic B).tray D where
  app i := liftStrictSh (hd i) (c.app i) (a i) (h i)
  naturality {i j} g := TraySh.Chart.ext (funext fun q => by
    rw [TraySh.Chart.post_stalk, liftStrictSh_stalk, liftStrictSh_stalk]
    apply strict_ext p (hd i q).whole0
    rw [Tray.Hom.comp_res, PLRing.Hom.comp_assoc, h, h]
    exact c.comm g q)

lemma liftStrict_source : (liftStrict hd c a h).source.post D.red = c := by
  rw [← TrayCoeffs.Chart.res_drop]
  exact PLRingCoeffs.Chart.ext (funext fun i => PLRingSh.Chart.ext (funext (h i)))

end

end

lemma anchor_scalar {Q : PLRing.{0,0}} [FontaineBase p Q.A] [PMRoots p Q.log]
    [StrictBase p B] (f : B →+* Q.A) (x) :
    reduce p Q s n (PD.scalar p s.len n f x) =
      (anchor p Q s n).ring (f x) := by
  rw [PD.scalar_eq]
  exact anchor_extends p Q s n _ _ (by
    rw [Ainf.θmod_eq, Ainf.θ_scalar, PadicFinish.mod_of])

lemma Reduces.scalar [StrictBase p B] (f : B →+* R) (x) :
    Reduces p s n (PD.scalar p s.len n f x) (f x) :=
  anchor_scalar p s n (Q := trivialInput R) f x

lemma fits_vCoeffs (j q) : Fits p s n (((vCoeffs p s n G).obj j).stalk q) :=
  fits p ((input (G.obj j)).stalk q) s n

lemma strict_unique [StrictBase p B]
    {a b : TrayCoeffs.Chart (basic B).tray (vCoeffs p s n G)}
    (h : a.source.post (vCoeffs p s n G).red = b.source.post (vCoeffs p s n G).red) :
    a = b :=
  strict_chart_ext (fits_vCoeffs p s n) h

section
variable [StrictBase p B]
variable (c : PLRingCoeffs.Chart (Prelog.units B).bundle ((valPL .small).reindex G))

def strictStalk (j q) : (basic B).tray.Hom (((vCoeffs p s n G).obj j).stalk q) :=
  Tray.basicLift
    ((equiv p ((input (G.obj j)).stalk q) s n).toRingHom.comp
      (PD.scalar p s.len n ((c.app j).stalk q).ring))
    (fun _ => rfl)

lemma strictStalk_drop (j q) :
    (strictStalk p s n c j q).res.comp (basic B).drop =
      ((c.post (anchorMap p s n G)).app j).stalk q := by
  rw [PDBase.res_drop]
  exact units_ext (tray p ((input (G.obj j)).stalk q) s n).res_isLog
    (anchor_scalar p s n (Q := (input (G.obj j)).stalk q) ((c.app j).stalk q).ring)

end

variable [StrictBase p W]

/-- Unramified scalar chart, doesn't require a Fontaine base
through which the ground ring factors. The source tray is also defeq
`Tray.basic W`. -/
def strictChart (z : ValBase G W) :
    TrayCoeffs.Chart (basic W).tray (vCoeffs p s n G) :=
  liftStrict (fits_vCoeffs p s n) _ _ (strictStalk_drop p s n z.chart)

lemma strictChart_f (z : ValBase G W) (j q) :
    (((strictChart p s n z).app j).stalk q).f =
      PD.scalar p s.len n (show W →+* _ from ValSite.smallConst (z.π j) q) := rfl

lemma strictChart_source (z : ValBase G W) :
    (strictChart p s n z).source.post (vCoeffs p s n G).red =
      z.chart.post (anchorMap p s n G) :=
  liftStrict_source (fits_vCoeffs p s n) _ _ (strictStalk_drop p s n z.chart)

lemma reindex_strictChart (z : ValBase G W) (F : I ⥤ J) :
    (strictChart p s n z).reindex F = strictChart p s n (z.reindex F) := rfl

lemma constChart_strict (σ : W →+* R) :
    (constChart p s n u).pre (basicMap p s n (PD.scalar p s.len n σ)) =
      strictChart p s n (u.pre σ) := by
  apply strict_unique
  rw [strictChart_source]
  exact source_basic p s n u _ σ (Reduces.scalar p s n σ)

variable {W' : Type} [CommRing W'] [StrictBase p W'] (z : ValBase G W)

variable {s n} in
lemma lower_strictChart {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (strictChart p s n z).post (lowerMap p G k h) = strictChart p t m z :=
  TrayCoeffs.Chart.ext (funext fun j => TraySh.Chart.ext (funext fun q =>
    Tray.basic_ext (PD.lower_scalar (Cut.len_mono k)
      (ENat.natCast_le_natCast.mpr h) (show W →+* _ from ValSite.smallConst (z.π j) q))))

lemma strictChart_pre (σ : W' →+* W) :
    (strictChart p s n z).pre (Tray.basicMap σ) = strictChart p s n (z.pre σ) := by
  apply strict_unique
  rw [strictChart_source, ValBase.pre_chart, ← PLRingCoeffs.Chart.post_pre,
    ← strictChart_source, PLRingCoeffs.Chart.post_pre]
  rfl

lemma pull_strictChart (η : H ⟶ G) :
    (strictChart p s n z).post (pull p s n η) = strictChart p s n (z.pull η) := by
  apply strict_unique
  rw [strictChart_source, ValBase.pull_chart, TrayCoeffs.Chart.post_source]
  change (strictChart p s n z).source.post ((pull p s n η).src.post (vCoeffs p s n H).red) =
    z.chart.post (((valPL .small).preMap η).post (anchorMap p s n H))
  rw [← TrayCoeffs.Map.res_red, ← pull_anchorMap]
  exact congrArg (·.post (pull p s n η).res) (strictChart_source p s n z)

lemma strictChart_natural (η : H ⟶ G) (z' : ValBase H W')
    (σ : W →+* W') (h : z.pull η = z'.pre σ) :
    (strictChart p s n z).post (pull p s n η) =
      (strictChart p s n z').pre (Tray.basicMap σ) := by
  rw [pull_strictChart, h, strictChart_pre]

lemma φ_scalar_point (σ : W →+* W) (h : ∀ x, (p : W) ∣ x ^ p - σ x)
    (f : W →+* R) (x) :
    PD.φ (PD.scalar p ⊤ n f x) = PD.scalar p ⊤ n f (σ x) := by
  have k (y) : (p : R) ∣ f y ^ p - (f.comp σ) y := by
    simpa only [map_natCast, map_sub, map_pow, RingHom.comp_apply] using map_dvd f (h y)
  exact (PD.φ_scalar p n k x).trans (PD.scalar_pre p ⊤ n f σ x).symm

lemma φ_strictChart (σ : W →+* W) (h : ∀ x, (p : W) ∣ x ^ p - σ x) :
    (strictChart p .coarse n z).post (φMap p n G) =
      (strictChart p .coarse n z).pre (Tray.basicMap σ) := by
  refine TrayCoeffs.Chart.ext (funext fun j =>
    TraySh.Chart.ext (funext fun q => Tray.basic_ext (φ_scalar_point p n σ h
      (ValSite.smallConst (z.π j) q))))

end OAI.NumberTheory.Transcendence.Deep.PM

namespace OAI.NumberTheory.Transcendence.Deep

lemma zp_frob (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ^ p - x := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]

instance zp_strictBase (p : ℕ) [Fact p.Prime] : StrictBase p ℤ_[p] :=
  .of_frob (IsRegular.of_ne_zero (NeZero.ne _)) (.refl _)
    (fun x => dvd_sub_comm.mpr (zp_frob p x))

end OAI.NumberTheory.Transcendence.Deep
