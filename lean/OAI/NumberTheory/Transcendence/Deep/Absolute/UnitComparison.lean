module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Single
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Symbol
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ComparisonProof
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification

/-! Unit comparison on a good pair. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

namespace ValSite

lemma gScaleEquiv_push {X Y : PairScheme} (f : X ⟶ Y)
    (s : ValScale) (p : ValPoint X) (x) :
    gScaleEquiv s p ((logScaleMap s f).gMap p x) =
      gScaleEquiv s (p.push f) x :=
  PrelogSh.gInvEval_natural _ _ (logScaleMap s f) p (RingHom.id _) (fun _ => rfl) x

end ValSite

namespace Period
open Arith.Local Weave ValSite

variable {p : ℕ} [Fact p.Prime] {X : Sch p}

abbrev specializePL := (valPL .small).preMap (specialize p)
abbrev targetPair (X : Sch p) := (arith p).obj X
abbrev sourcePair (X : Sch p) := (gen p).obj X

variable (b : Γ(X.X, ⊤)ˣ)

def arCoord : (logScale (targetPair X) .small).GRaw := gCoordΓ _ b
def geCoord : (logScale (sourcePair X) .small).GRaw := gCoordΓ _ b

lemma arCoord_global : (logScale (targetPair X) .small).gGlobal (arCoord b) :=
  gCoordΓ_small_global (X := targetPair X) b

lemma specialize_sym :
    (specializePL.app X).symMap (arCoord b) = geCoord b := by
  funext (q : ValPoint (sourcePair X))
  let f := (specialize p).app X
  apply (gScaleEquiv .small q).injective
  change gScaleEquiv .small q ((logScaleMap .small f).gMap q
    (arCoord b (q.push f))) = _
  rw [gScaleEquiv_push, arCoord, geCoord, gCoordΓ, gCoordΓ, gScaleEquiv_coord,
    gScaleEquiv_coord]
  have e : ValPoint.largePt (q.push f) = ValPoint.largePt q := by
    rw [ValPoint.largePt_push]
    exact Scheme.pt.pt_id (show X.X.pt _ from q.largePt)
  exact congrArg (fun z : X.X.pt q.idx.large => Units.map z.evalOs.toMonoidHom
    (LogSch.unitRaw X.X b z.support)) e

section Sn

open LogSch

variable (B : Sn p)

abbrev dlogInput := B.family.total.log

lemma sn_sym (b : Γ(B.U.X, ⊤)ˣ) {y}
    (hy : (dlogInput B).gGlobal y)
    (he : B.logJ.hom.log.gRawMap y = gUnitRaw B.U.X b) :
    ((snCenters p).pl.app B).symMap y = geCoord b :=
  HasLogCenter.gRawMap_of_unit (X := sourcePair B.U) (j := B.logJ.hom)
    (u := LogSch.unitRaw B.U.X b) ((snCenters p).has B) hy he

end Sn

end Period
end OAI.NumberTheory.Transcendence.Deep

namespace OAI.NumberTheory.Transcendence.PLRingCoeffs.Chart

attribute [local irreducible] CxSh.Arrow.rg CxSh.god TraySh.U TraySh.U.map

variable {J : Type*} [Category* J] {S T : Sites J}
    {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
    {K R : Type} [CommRing K] [CommRing R]
    (c : Chart (Prelog.units K).bundle P)
    (d : Chart (Prelog.units R).bundle Q)
    (L : ℕ) (i : J)

abbrev symbol (y : (P.obj i).log.GRaw) :
    ((c.UB L).obj i).cdga.cx.Rsections.H 1 :=
  (c.valid_basic i).symbol L y

lemma UBmap_symbol {g : T.Map S} (φ : K →+* R) (p : Map g P Q)
    (w : c.post p = d.pre (Prelog.unitsMap φ).bundle)
    {y} (hy : (P.obj i).log.gGlobal y) :
    ((c.UBmap d (le_refl (L : ℕ∞)) φ p w).app i).cdga.cx.rg.H 1 (c.symbol L i y) =
      d.symbol L i ((p.app i).symMap y) :=
  (c.valid_basic i).map_symbol (d.valid_basic i) le_rfl (PDBase.basic_map φ) _
    (Chart.congr_app w i) hy

lemma eval_symbol {g : T.Map S} {A : TrayCoeffs T}
    (a : TrayCoeffs.Chart (PDBase.basic K).tray A) (r : Map g P A.res)
    (w : c.post r = a.source.post A.red)
    {y} (hy : (P.obj i).log.gGlobal y) :
    ((c.valid_basic.eval L a r w).app i).cdga.cx.rg.H 1 (c.symbol L i y) =
      ((A.plus L).obj i).dlogClass ((A.plus_level L) i) (((A.plusBase L).res.app i).symMap
        ((r.app i).symMap y)) :=
  (c.valid_basic i).eval_symbol (a.app i) (r.app i) (Chart.congr_app w i) hy

end OAI.NumberTheory.Transcendence.PLRingCoeffs.Chart

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave Cell

attribute [local irreducible] CxSh.Arrow.rg CxSh.god Coeffs.Arrow.hcell
  TraySh.U TraySh.U.map TraySh.trunc PM.tray
  arCoord geCoord PLRingSh.Chart.Valid.symbol

variable {p : ℕ} [Fact p.Prime] (L : ℕ) (B : Sn p)

section Val

variable {X : Sch p} (b : Γ(X.X, ⊤)ˣ)

def arithClass : (A p L).hcell (single X) 1 :=
  ((A p L).hSingle X 1).symm ((baseZ p).chart.symbol L X (arCoord b))

def genericClass :=
  (baseK p).chart.symbol L X (geCoord b)

lemma loc_arithClass :
    (R p L).hSingle X 1 ((loc p L).hcell _ _ (arithClass L b)) =
      genericClass L b := by
  rw [TrayCoeffs.Map.hSingle_hcell, arithClass, AddEquiv.apply_symm_apply,
    genericClass, ← specialize_sym, loc, PLRingCoeffs.Chart.UBmap_symbol _ _ _ _ _ _ _
      (arCoord_global b)]

section
open PM

variable (n : ℕ)

abbrev stampedClass :=
  (V p n L).dlogClass ((vCoeffs p (.fine L) n (arith p)).plus_level L) X
    (((basePlus p (.fine L) n (arith p)).res.app X).symMap
      (((anchorMap p (.fine L) n (arith p)).app X).symMap (arCoord b)))

lemma eval_arithClass :
    (evalA p (.fine L) n).hcell _ _ (arithClass L b) = stampedClass L b n := by
  apply ((V p n L).hSingle X 1).injective
  rw [TrayCoeffs.Map.hSingle_hcell, arithClass, AddEquiv.apply_symm_apply, stampedClass,
    TrayCoeffs.hSingle_dlog]
  exact (baseZ p).chart.eval_symbol L X (strictChart p (.fine L) n (baseZ p))
    (anchorMap p (.fine L) n (arith p)) (strictChart_source ..).symm (arCoord_global b)

abbrev MatchesKummer (e : Cyclo p (O p)) (κ : (single X).ETZ p 1) :=
  ∀ n : ℕ, ∃ z : KummerRoot.On (p^n) X.X, z.ζ = Sp.adj
      (((arith p).obj X).hom ≫ (baseO p).π X) (e.z n) ∧
    singleEX (SFT.forget _) _ 1 X (κ n) = z.kummer b

attribute [local semireducible] arCoord

lemma stamp_arithClass {e : Cyclo p (O p)} {κ : (single X).ETZ p 1}
    (hk : MatchesKummer b e κ) :
    Stamp p L _ 1 (arithClass L b) ((-PD.t L ⊤ e) ⊗ₜ[ℤ_[p]] κ) := by
  intro n
  obtain ⟨z,hz,h⟩ := hk n
  exact (eval_arithClass L b n).trans (period_kummer p L n (baseO p) e X z hz b κ h).symm

end
end Val

open Geo LogSch

variable (b : Γ(B.U.X, ⊤)ˣ)
    {y : (dlogInput B).GRaw}
    (hy : (dlogInput B).gGlobal y)
    (he : B.logJ.hom.log.gRawMap y = gUnitRaw B.U.X b)

abbrev logClass :
    ((Log (Qpbar p)).obj (op B)).H 1 :=
  B.family.diff.symbol hy

include hy he in
lemma sn_symbol :
    here B 1 (sn p L) ((snChart p).symbol L B y) = genericClass L b := by
  rw [genericClass, ← sn_sym B b hy he]
  exact (snChart p).UBmap_symbol ((baseK p).chart.reindex (openF p)) L B (.id _)
    (snCenters p).pl (sn_chart p) hy

lemma sn_matches :
    here B 1 (snBasic p L) ((snChart p).symbol L B y) =
      here B 1 ((snOmega p).toTrunc L) (logClass B hy) :=
  DiffSh.AllowsBase.fine_symbol hy (permits p B) _ rfl L

private lemma symbol_allows {S T : Site} {R : RingSh S} {U : RingSh T}
    {P : PrelogSh R} {Q : PrelogSh U} {f : Geom T S}
    {r : RingSh.Map f R U} {φ : P.Map Q r}
    {D : DiffSh P} {E : DiffSh Q} (h : D.Allows E φ)
    {y z} (hy : P.gGlobal y) (hz : Q.gGlobal z) (he : φ.gRawMap y = z) :
    h.map.cx.rg.H 1 (D.symbol hy) = E.symbol hz := by
  unfold DiffSh.symbol
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← CxSh.Arrow.intoRsections, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    Cx.Hom.H_cl _ (D.cycle_gDlog₁ hy), h.global_gDlog₁ hy hz he]

include he in
lemma logClass_deRham :
    singleFromLog 1 B (logClass B hy) = B.U.dlogD b := by
  apply (singleD 1 B.U).injective
  rw [singleFromLog_eq, SFT.dlogD, SFT.singleD_formsD, dRforms,
    Cx.NatX.comp_app, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  apply congrArg
  exact symbol_allows (LogFam.Map.allows B.logJ) hy (gGlobal_gUnitRaw b) he

set_option maxHeartbeats 1000000 in
lemma witness_unit {e : Cyclo p (O p)} {κ : (single B.U).ETZ p 1}
    (hk : MatchesKummer b e κ) :
    Witness p L _ 1 (B.U.dlogD b)
      (PP.pay L ((-PD.t L ⊤ e) ⊗ₜ[ℤ_[p]] κ)) := by
  obtain ⟨y, hy, he⟩ := (SnPair.extend_unit B B.logJ.hom rfl b).exists
  rw [← logClass_deRham B b hy he]
  exact witness_single B 1 L _ _ _ (sn_matches L B hy)
    ((sn_symbol L B b hy he).trans (loc_arithClass L b).symm)
    (stamp_arithClass L b hk)


lemma gm_matches (ι : qbar →+* Qpbar p) :
    MatchesKummer (Gm.coord (Qpbar p)) (tateCycloAt p ι) (Gm.kummerZ ι p) := by
  intro n
  refine ⟨_, ?_, Gm.singleEX_kummerZ ι p n⟩
  let X := Gm (Qpbar p)
  change _ = Sp.adj ((X.π ≫ Sp.map (incl p)) ≫ 𝟙 _) ((tateCycloAt p ι).z n)
  rw [Category.comp_id, Sp.adj_comp_map]
  exact congrArg (Sp.adj X.π) (tateCycloAt_z p ι n).symm

theorem TateCalculation.assemblyStep : TateCalculation where
  witness ι L := witness_unit L (Gm.snPair _) _ (gm_matches ι)

end OAI.NumberTheory.Transcendence.Deep.Period
