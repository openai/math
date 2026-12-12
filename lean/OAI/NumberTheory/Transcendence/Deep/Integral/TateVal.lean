module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Val
public import OAI.NumberTheory.Transcendence.Deep.Integral.DLog
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Kummer
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Tate

/-!
# Tate calculation in valuation-site period cohomology

Identify dlog classes of units with −t times their Kummer classes.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

namespace PM

variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ)
variable (P : PLRing.{0,0}) [FontaineBase p P.A] [PMRoots p P.log]

/-- Groupified symbol map. -/
def gSymbol : P.log.G →* (tray p P s n).log.G :=
  P.log.gLift ((tray p P s n).log.ι.comp (symbol p P s n))

variable {P}

lemma gSymbol_ι (m : P.M) :
    gSymbol p s n P (P.log.ι m) = (tray p P s n).log.ι (symbol p P s n m) :=
  P.log.gLift_ι ..

lemma gRed_symbol (x : P.log.G) :
    (tray p P s n).gRed (gSymbol p s n P x) =
      (anchor p P s n).log.gMap (x^(p^n)) := by
  obtain ⟨a,b,rfl⟩ := P.log.ι_surj x
  rw [map_div, map_div,gSymbol_ι,gSymbol_ι,Tray.gRed_ι,Tray.gRed_ι,
    red_symbol,red_symbol,div_pow,map_div,← map_pow,← map_pow,
    Prelog.Hom.gMap_ι, Prelog.Hom.gMap_ι]

variable (L : ℕ)

/-- The kernel logarithm of the root of unity symbol is precisely t. -/
lemma gKerLog_symbol (e : Cyclo p P.A) (m : P.M) (hm : P.α m = e.z n)
    (x : (tray p P (.fine L) n).gKer)
    (hx : x.1.toMul = gSymbol p (.fine L) n P (P.log.ι m)) :
    (tray p P (.fine L) n).gKerLog (L := L) (tray_at p P (.fine L) n) x =
      equiv p P (.fine L) n (PD.t L n e) := by
  rw [Tray.gKerLog_eq,
    Tray.gKerM_eq _ x _ ((gSymbol_ι ..).symm.trans hx.symm),
    α_symbol, hm, PD.t_eq_pmLog e (k := L) (by simp),
    PD.ε_tau e (le_refl (n : ℕ∞)), zero_add, ← τ_def]
  rw [← map_one (equiv p P (.fine L) n), ← map_sub]
  exact (map_pmLog (equiv p P (.fine L) n).toRingHom _ _ _ _
    (fun i => (iso p P (.fine L) n).dpow i _)).symm

end PM

namespace ValSite
open KummerRoot

variable (X : PairScheme)

/-- Bring étale units to the groupified log via the valuation ring. -/
def unitGroup :
    ((left X).pullAb (UnitsSh X.left)).Hom (logScale X .small).gAb where
  app q :=
    (MonoidHom.toAdditive (gScaleEquiv .small q).symm.toMonoidHom).comp
      ((leftRing X).unitsAb.app q)
  map := by
    intro U s h
    refine (gScaleEquiv_good X .small).reflect
      (fun q => (gScaleEquiv .small q).injective) ?_
    exact ((leftRing X).unitsAb.map h).congr fun q x =>
      ((gScaleEquiv .small q).apply_symm_apply _).symm

variable {X}

lemma eval_unitGroup (q : ValPoint X) (a) :
    gScaleEquiv .small q ((unitGroup X).app q a) =
      Units.map (leftRing X q) (Additive.toMul a) :=
  (gScaleEquiv .small q).apply_symm_apply _

abbrev gCoordΓ (s) (a : Γ(X.left, ⊤)ˣ) : (logScale X s).GRaw :=
  gCoord s (fun x => Units.map (X.left.germOs ⊤ x trivial) a)

lemma unitGroup_section (q : ValPoint X) (a : Γ(X.left, ⊤)ˣ) :
    (unitGroup X).app q (unitD0 a (left X q)) = gCoordΓ .small a q := by
  apply (gScaleEquiv .small q).injective
  erw [eval_unitGroup,gCoordΓ,gScaleEquiv_coord]
  exact Units.ext ((q.largePt.etEval_germ a).trans
    (q.largePt.evalOs_germOs_top a).symm)
lemma gCoordΓ_small_global (a : Γ(X.left, ⊤)ˣ) :
    (logScale X .small).gGlobal (gCoordΓ .small a) := by
  rw [← show (fun q => (unitGroup X).app q (unitD0 a (left X q))) = gCoordΓ .small a from
      funext fun q => unitGroup_section q a]
  exact (unitGroup X).map.global ((left X).pull_global (unitD0_global a))

lemma unitGroup_root (q : ValPoint X) {k : ℕ} (z : On k X.left)
    {R : Type} [CommRing R] (u : X.right ⟶ Sp R) (r : R)
    (h : z.ζ = Sp.adj (X.hom ≫ u) r) :
    ∃ m : (logScale X .small).M q,
      (logScale X .small).α q m = smallConst u q r ∧
      (unitGroup X).app q (z.expSh.app (left X q) (1 : ZMod k)) = (logScale X .small).ι q m := by
  let w : (large X q)ˣ :=
    gScaleEquiv .small q ((unitGroup X).app q (z.expSh.app (left X q) (1 : ZMod k)))
  have e : w.val = q.idx.incl (smallConst u q r) := by
    rw [show w = _ from eval_unitGroup q (z.expSh.app (left X q) (1 : ZMod k))]
    change q.largePt.etEval (q.largePt.etPoint.germ (z.exp 1)) = _
    rw [exp_one, Scheme.pt.etEval_germ]
    change q.largePt.evalΓ z.ζ = _
    rw [h, Scheme.pt.evalΓ_adj, incl_smallConst]
  have hw : IsUnit (q.idx.incl (smallConst u q r)) := e ▸ w.isUnit
  refine ⟨⟨_,hw⟩,rfl,(gScaleEquiv .small q).injective ?_⟩
  rw [gScaleEquiv_ι]
  exact Units.ext e

end ValSite

namespace PM
open KummerRoot

attribute [local irreducible] CxSh.Arrow.rg CxSh.god CxSh.sectionCx

/-- Compute a delta class using Kummer. Here f maps the étale units
to B and is such that:

* locally, root sections for the given unit give lifts for delta,
* on roots of unity f lands in the kernel,
* h₀ on the image of the root of unity matches the given arrow,
* h₁ vanishes on the image of f.

The minus sign is because the normalized Kummer cocycle uses minus
the coboundary of the root section.
-/
lemma δ_kummer
    {S : Site} {B : AbSh S} {C : AbSh S} {q : B.Hom C} {M : CxSh S}
    (c : CxSh.Connecting q M)
    {X : Scheme.{0}} {k : ℕ}
    (z : On k X) (b : Γ(X, ⊤)ˣ)
    (u : (CxSh.const (EtSite X) (Cx.single 0 (ZMod k))).Arrow M)
    (f : (u.base.pullAb (UnitsSh X)).Hom B)
    {x : C.D0}
    (lift : ∀ p y, k • y = unitD0 b (u.base p) → q.app p (f.app p y) = x p)
    (ker : ∀ p a, q.app p (f.app p (z.expSh.app _ a)) = 0)
    (generator : ∀ p t,
      q.kernelι.app p t = f.app p (z.expSh.app _ (1 : ZMod k)) →
      c.h₀.app p t = (u.app p).f 0 (Cx.single.mk 0 (1 : ZMod k)))
    (zero : ∀ p y, c.h₁.app p (f.app p y) = 0) :
    c.δ x = u.rg.H 1 (-z.kummer b) := by
  let := z.neZero
  obtain ⟨r,hr,he⟩ := Cx.cl_surj (z.kummer b)
  obtain ⟨s,hs,h⟩ := (hasKummer_iff_kummer ..).mpr ⟨hr,he⟩
  rw [← he, ← Cx.cl_neg hr]
  refine c.δ_of_constant u z.expSh f hr.neg s ?_ ker ?_ (fun _ => zero _ _)
    (fun p => lift p _ (congrFun hs (u.base p)))
  · rw [map_neg]; exact h
  · intro p (a : ZMod k) t ht
    obtain ⟨t₁,h₁⟩ := (q.kernelι_exact p _).mp (ker p (1 : ZMod k))
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, a = n • (1 : ZMod k) :=
      ⟨a.val, by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]⟩
    have e : t = n • t₁ := q.kernelι_injective p (by
      rw [map_nsmul,h₁,ht,map_nsmul]; exact map_nsmul _ _ _)
    rw [e,map_nsmul,generator p _ h₁,map_nsmul,map_nsmul]

open ValSite

variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ)
variable (X : PairScheme) [ValOK p X]

def vGSymbol :
    (input X).log.gAb.Hom (vTray p s n X).src.log.gAb where
  app q := (gSymbol p s n ((input X).stalk q)).toAdditive
  map := by
    refine ((input X).log.gMap_iff'
      (H := (vTray p s n X).src.log.G)
      (h := (vTray p s n X).src.log.gSheets)
      (fun q => gSymbol p s n ((input X).stalk q))).mpr ?_
    intro U t ht
    exact ((vTray p s n X).src.log.good_ι (symbol_sheets p (input X) s n ht)).congr
      fun q x => (gSymbol_ι p s n (P := (input X).stalk q) _).symm

def etSymbol : ((left X).pullAb (UnitsSh X.left)).Hom (vTray p s n X).src.log.gAb :=
  (vGSymbol p s n X).comp (unitGroup X)

lemma etSymbol_red (q) (y) :
    (vTray p s n X).gRed.app q ((etSymbol p s n X).app q y) =
      (vAnchor p s n X).log.gMap q ((unitGroup X).app q (p^n • y)) := by
  rw [map_nsmul]
  exact gRed_symbol p s n _

lemma etSymbol_root (q) (z : On (p^n) X.left) (a) :
    (vTray p s n X).gRed.app q ((etSymbol p s n X).app q (z.expSh.app _ a)) = 0 := by
  have hz : p^n • z.expSh.app (left X q) a = 0 :=
    (z.expSh_exact (left X q) _).mpr ⟨a,rfl⟩
  erw [etSymbol_red]
  exact (congrArg ((vAnchor p s n X).log.gMap q)
    ((congrArg ((unitGroup X).app q) hz).trans (map_zero _))).trans (map_one _)

lemma vTray_at : (vTray p s n X).At s.len := fun _ => tray_at p _ s n

lemma vTray_term_one (q) : Subsingleton (((vTray p s n X).stalk q).cx.E 1) :=
  subsingleton_of_forall_eq 0 (fun x =>
    CDGA.e_ext (((tray_deg p ((input X).stalk q) s n _ _).mp x.property).resolve_left
      (by decide)))

attribute [local irreducible] tray

variable {X}
variable (L : ℕ)
variable {R : Type} [CommRing R] (u : X.right ⟶ Sp R) (e : Cyclo p R)

lemma vTray_kummer
    (z : On (p^n) X.left) (hz : z.ζ = Sp.adj (X.hom ≫ u) (e.z n))
    (F : ((left X).pullCx (CxSh.const _ (Cx.single 0 (ZMod (p^n))))).Hom
      (vTray p (.fine L) n X).cdga.cx)
    (hF : ∀ q, (F.app q).f 0 (Cx.single.mk 0 (1 : ZMod (p^n))) =
      equiv p ((input X).stalk q) (.fine L) n (PD.t L n (e.map (smallConst u q))))
    (b : Γ(X.left, ⊤)ˣ) :
    (vTray p (.fine L) n X).dlogClass (L := L) (vTray_at _ _ _ _)
        ((vAnchor p (.fine L) n X).log.gRawMap (gCoordΓ .small b)) =
      (CxSh.Arrow.ofHom _ F).rg.H 1 (-z.kummer b) := by
  refine δ_kummer _ z b (CxSh.Arrow.ofHom _ F) (etSymbol p (.fine L) n X)
    ?_ (fun q => etSymbol_root _ _ _ _ q z) ?_ (fun q _ =>
      (vTray_term_one _ _ _ _ q).allEq ..)
  · intro q y hy
    erw [etSymbol_red]
    exact congrArg ((vAnchor p (.fine L) n X).log.gMap q)
      ((congrArg ((unitGroup X).app q) hy).trans (unitGroup_section q b))
  · intro q t ht
    obtain ⟨m,hm,w⟩ := unitGroup_root q z u (e.z n) hz
    exact (gKerLog_symbol p n (P := (input X).stalk q) L
      (e.map (smallConst u q)) m hm t
      (ht.trans (congrArg (gSymbol p (.fine L) n ((input X).stalk q)) w))).trans
        (hF q).symm

end PM
end OAI.NumberTheory.Transcendence.Deep
