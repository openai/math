module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTray
public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaApply
import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof

/-! Comparison of U with log de Rham cohomology on SNC pairs. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local LogFam

section

variable {k : Type} [CommRing k] {J : Type*} [Category* J]

abbrev Families (k : Type) [CommRing k] :=
  LogFam (LogSch.units (Sp k))

/-- Property permitting fine comparison to de Rham. -/
abbrev Permits (F : J ⥤ Families k) :=
  (diffs F).AllowsBase (chart F)

lemma permits_units (X : J ⥤ SchFT k) : Permits (X ⋙ ofSFT _) :=
  (LogSch.unitsChart k).fam_allows _ (fun _ => LogSch.units_isCancel _)

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.trunc

variable {F : J ⥤ Families k}

def Matches (h : Permits F) {L : ℕ∞} {Y : Cell J} {i : ℤ}
    (x : (coeffs F).hcell Y i) (u : ((chart F).UB L).hcell Y i) : Prop :=
  (h.baseTray.toTrunc L).hcell Y i x = (h.basic L).hcell Y i u

lemma Matches.full (h : Permits F) {L : ℕ∞} {Y : Cell J} {i : ℤ}
    (ha : h.baseTray.At L) (u : ((chart F).UB L).hcell Y i) :
    Matches h ((h.basicFull ha).hcell Y i u) u := by
  unfold Matches
  rw [← TrayCoeffs.Map.hcell_post, h.basicFull_trunc]

attribute [local irreducible] Coeffs.Arrow.hcell CxSh.Arrow.rg CxSh.god

variable {l : Type} [CommRing l] {G : J ⥤ Families l}
    (h : Permits F) (e : Permits G)
    (φ : k →+* l) (η : DMap G F (LogSch.unitsMap (Sp.map φ)))
    {L K : ℕ∞}

abbrev omegaMap : TrayCoeffs.Map η.sitesMap h.baseTray e.baseTray :=
  h.baseMap e φ η.allows (chart_fam φ η)

abbrev famU (d : K ≤ L) :=
  (chart F).UBmap (chart G) d φ η.plsMap (chart_fam φ η)

lemma omega_sq (d : K ≤ L) :
    ((omegaMap h e φ η).truncMap d).arrow.comp (h.basic L).arrow =
      (e.basic K).arrow.comp (famU φ η d).arrow := by
  rw [← TrayCoeffs.Map.pre_arrow, ← TrayCoeffs.Map.post_arrow]
  exact congrArg TrayCoeffs.Map.arrow (h.basic_nat e d φ η.allows (chart_fam φ η))

lemma omega_trunc_sq (d : K ≤ L) :
    ((omegaMap h e φ η).truncMap d).arrow.comp (h.baseTray.toTrunc L).arrow =
      (e.baseTray.toTrunc K).arrow.comp (omegaMap h e φ η).arrow := by
  rw [← TrayCoeffs.Map.pre_arrow, ← TrayCoeffs.Map.post_arrow]
  exact congrArg TrayCoeffs.Map.arrow (TrayCoeffs.Map.truncMap_pre ..)

lemma Matches.natural (d : K ≤ L) {Y : Cell J} {i : ℤ}
    {x : (coeffs F).hcell Y i} {u : ((chart F).UB L).hcell Y i}
    (r : Matches h x u) :
    Matches e ((omegaMap h e φ η).hcell Y i x) ((famU φ η d).hcell Y i u) := by
  unfold Matches at r ⊢
  let τ := (omegaMap h e φ η).truncMap d
  calc
    _ = τ.hcell Y i ((h.baseTray.toTrunc L).hcell Y i x) :=
      (TrayCoeffs.Map.hcell_square (omega_trunc_sq h e φ η d) x).symm
    _ = τ.hcell Y i ((h.basic L).hcell Y i u) := congrArg (τ.hcell Y i) r
    _ = _ := TrayCoeffs.Map.hcell_square (omega_sq ..) u

lemma Matches.transfer (d : K ≤ L) {Y : Cell J} {i : ℤ}
    {x : (coeffs F).hcell Y i} {u : ((chart F).UB L).hcell Y i}
    (r : Matches h x u) :
    Matches e (η.coeffArrow.hcell Y i x) ((famU φ η d).hcell Y i u) :=
  Matches.natural h e φ η d r

end

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.trunc
  Coeffs.Arrow.hcell CxSh.Arrow.rg CxSh.god

variable {p : ℕ} [Fact p.Prime] {J : Type*} [Category* J]

namespace OverModel

variable {F G : J ⥤ Families (Qpbar p)} {M : J ⥤ LogSch}
  {B : Type} [CommRing B] {c : LogSch.DChart (Prelog.units B).bundle M}
  {α : B →+* W p} {m : total F ⟶ M}
  {Y : Cell J} {i : ℤ}

/-- The generic-fibre comparison with U agrees
modulo the L-th step of the Hodge filtration. -/
def Agrees (hm : OverModel c α m) (h : Permits F)
    (L : ℕ∞) (x : (coeffs F).hcell Y i) (y : (c.UB L).hcell Y i) : Prop :=
  Matches h x ((hm.gen L).hcell Y i y)

variable {hm : OverModel c α m} {h : Permits F} (e : Permits G)
    {L : ℕ∞} {x : (coeffs F).hcell Y i} {y : (c.UB L).hcell Y i}

private lemma gen_fam (η : DMap G F (LogSch.unitsMap (Sp.map (RingHom.id _))))
    (hg : OverModel c α (η.total ≫ m)) :
    (famU (.id _) η (le_refl L)).arrow.comp (hm.gen L).arrow = (hg.gen L).arrow := by
  rw [famU, gen, gen, ← TrayCoeffs.Map.comp_arrow, PLRingCoeffs.Chart.comp_UBmap]
  exact PLRingCoeffs.Chart.UBmap_arrow_congr rfl
    ((PLRingCoeffs.Map.comp_arrow ..).trans (LogSch.plsMap_comp η.total m).symm)


private lemma agrees_pre {g} (η : DMap G F g)
    (eg : g = LogSch.unitsMap (Sp.map (RingHom.id _)))
    (hg : OverModel c α (η.total ≫ m))
    (r : hm.Agrees h L x y) :
    hg.Agrees e L (η.coeffArrow.hcell Y i x) y := by
  subst g
  have a : ((famU (.id _) η (le_refl L)).comp (hm.gen L)).arrow = (hg.gen L).arrow := by
    rw [TrayCoeffs.Map.comp_arrow]
    exact gen_fam η hg
  rw [Agrees, ← TrayCoeffs.Map.hcell_congr a, TrayCoeffs.Map.hcell_comp_apply]
  exact Matches.transfer h e _ η _ r

lemma Agrees.pre (η : G ⟶ F) (r : hm.Agrees h L x y) :
    (hm.pre η).Agrees e L ((DMap.ofHom η).coeffArrow.hcell Y i x) y :=
  agrees_pre e (DMap.ofHom η) (by rw [Sp.map_id, LogSch.unitsMap_id]) (hm.pre η) r

end OverModel

abbrev snF (p : ℕ) [Fact p.Prime] := SnPair.log (Sp (Qpbar p))

lemma sn_good (p : ℕ) [Fact p.Prime] :
    (diffs (snF p)).GoodBase (snChart p) := by
  let := LogSch.DivisorFacts.assemblyStep
  exact LogSch.unitsChart_fam_good (fun X => X.boundary.hasCoord)

lemma permits (p : ℕ) [Fact p.Prime] : Permits (snF p) :=
  (sn_good p).allowsBase

lemma permits_sn (X : J ⥤ SNC (Qpbar p)) : Permits (X ⋙ snF p) :=
  (permits p).reindex X

abbrev snOmega (p : ℕ) [Fact p.Prime] := (permits p).baseTray

abbrev snBrutal (p : ℕ) [Fact p.Prime] := (snOmega p).trunc

abbrev snBasic (p : ℕ) [Fact p.Prime] (L : ℕ∞) : (S p L).Hom (snBrutal p L) :=
  (permits p).basic L

lemma snBasic_reindex (X : J ⥤ SNC (Qpbar p)) (L : ℕ∞) :
    (snBasic p L).reindex X = (permits_sn X).basic L :=
  (permits p).basic_reindex X

end OAI.NumberTheory.Transcendence.Deep.Period
