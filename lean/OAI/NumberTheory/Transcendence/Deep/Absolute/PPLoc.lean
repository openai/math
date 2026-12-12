module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.LocInput
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArGeneric
public import OAI.NumberTheory.Transcendence.Deep.Absolute.GenU
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEtale
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValCoherence

/-! Passage to the generic fibre gives an isogeny on cohomology. -/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

namespace ValPoint

open ValSite

variable {X : PairScheme} (x : ValPoint X) (s : ValScale)

private lemma ext_pl {P Q : PLRing} (i : Function.Injective Q.log.α)
    {φ ψ : P.Hom Q} (h : φ.ring = ψ.ring) : φ = ψ := by
  refine PLRing.Hom.ext h (MonoidHom.ext fun x => i ?_)
  rw [φ.log.comm, ψ.log.comm, h]

lemma widen_actPL :
    (x.widenGen s).actPL (scalePL X .small) =
      (logIncludeSmall X s).bundle.stalk x :=
  ext_pl (logScale_injective X .small _) (x.widenGen_small s)

lemma widen_loc [Tray.U.ConstLocality.{0,0,0,0,0,0}] (p : ℕ) (h : IsUnit (p : x.idx.large))
    (B : Type) [CommRing B] (L : ℕ)
    (f : (TraySh.const (ValSite X) (Tray.basic B)).res.Hom (scalePL X .small)) :
    ((x.widenGen (.invert p)).actCx
      ((TraySh.const _ (Tray.basic B)).U L f).cdga.cx).NQiso p := by
  let s := ValScale.invert p
  let φ := (logIncludeSmall X s).bundle.stalk x
  let y := x.widen s
  let g := x.widenGen s
  have e : φ.comp (f.stalk x) = (f.stalk y).comp (Tray.Hom.id _).res := by
    have := g.act_square f
    rw [x.widen_actPL s, Site.Gen.actTray_const] at this
    exact this
  rw [Site.Gen.actCx_U]
  erw [Tray.U.map_congr (h' := e) (g.actTray_const (Tray.basic B)) (x.widen_actPL s)]
  exact Tray.U.locN p (fun e => (ENat.natCast_ne_top _ e).elim)
    φ (logInclScale_strict X s.small_le x)
    (x.idx.localization_invert p h) e

end ValPoint

lemma arSpace.qcqs {B k : Type} [CommRing B] [Field k] (ι : B →+* k) (X : SchFT k) :
    PairQCQS ((arSpace ι).obj X) :=
  ⟨QuasiCompact.compactSpace_of_compactSpace X.π, quasiSeparatedSpace_of_quasiSeparated X.π,
   inferInstanceAs (CompactSpace (Sp B)), inferInstanceAs (QuasiSeparatedSpace (Sp B))⟩

namespace Period

section

variable {J : Type*} [Category* J] {S T : Sites J}

lemma tray_GE (P : TrayCoeffs S) (i) : (P.cdga.cx.obj i).IsGE 0 :=
  fun x => CDGA.isGE_zero _ ((P.obj i).stalk x).nonneg

lemma tray_stalk_qiso {f : T.Map S} {P : TrayCoeffs S} {Q : TrayCoeffs T}
    (u : TrayCoeffs.Map f P Q) (h : u.IsIso) (i x) :
    (((u.arrow.cdga.cx.app i).app x)).Qiso :=
  CDGA.Hom.qiso_of_bijective _ (h i x).toBijective

end

open Arith.Local

variable (p : ℕ) [Fact p.Prime]

lemma pUnit : IsUnit (p : Qpbar p) :=
  .mk0 _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

lemma pUnit_large {X : SchFT (Qpbar p)} (x : ValPoint ((arith p).obj X)) :
    IsUnit (p : x.idx.large) := by
  simpa using (pUnit p).map (Scheme.pt.toRingHom (X.π.pt x.largePt))

variable [ValCompactness] [SiteTower.Continuity.{1,1,0,0,0}] [Tray.U.ConstLocality.{0,0,0,0,0,0}]

lemma loc_nQiso (L : ℕ) (X : SchFT (Qpbar p)) :
    ((locSeries p L).app (Opposite.op X)).NQiso p :=
  arSpace.generic_nQiso.{0,0} denoms (pUnit p)
    (arSpace.qcqs (incl p) X).cohCompactSite
    (tray_GE (A p L) X).boundedBelow (tray_GE (R p L) X).boundedBelow
    ((locC p L).app X) rfl
    (fun y => (tray_stalk_qiso _ (loc_isIso p L) X y).nQiso)
    (fun x => x.widen_loc p (pUnit_large p x) ℤ_[p] L
      (((baseZ p).chart.valid_basic.boundary).app X))

lemma loc_ni (L : ℕ) (X : Cell (SchFT (Qpbar p))) (i : ℤ) :
    NIso p (Weave.cohMap (locSeries p) L X i) :=
  X.nQiso_cohNat (f := locSeries p L) (fun _ => loc_nQiso p L _) i

end Period
end OAI.NumberTheory.Transcendence.Deep
