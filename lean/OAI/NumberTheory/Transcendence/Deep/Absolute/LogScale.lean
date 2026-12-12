module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Scale
public import OAI.NumberTheory.Transcendence.Deep.Integral.GroupsSh
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch

/-!
# Log structure for valuation pairs

Use the multiplicative submonoid of elements mapping to units in the
large valuation ring. This is perfectly suited for center maps.

* `ValSite.logScale X s` : the pre-log sheaf at this scale
* inclusions among scales, strictly log
* log pull along a center map
* evaluation of groupification sections
-/

@[expose] public section
noncomputable section

open Function AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace Prelog.Hom

variable {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
  {P : Prelog A} {Q : Prelog B}

/-- Localization criterion for strictness. -/
lemma IsStrict.of_clear (φ : P.Hom Q f) (hq : Q.IsLog)
    (hi : Injective φ.map)
    (h : ∀ z : Q.M, ∃ x y, IsUnit (φ.map y) ∧ z * φ.map y = φ.map x) :
    φ.IsStrict := by
  rw [IsStrict.iff_lift_bijective hq]
  let R := P.push f
  constructor
  · intro a b e
    obtain ⟨m,u,rfl⟩ := R.assoc_surj a
    obtain ⟨n,v,rfl⟩ := R.assoc_surj b
    rw [map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, map_unit _ _ hq,
      map_unit _ _ hq] at e
    change φ.map m * hq.unit u = φ.map n * hq.unit v at e
    obtain ⟨x, y, hy, he⟩ := h (hq.unit (u / v))
    have hx : IsUnit (φ.map x) := he ▸ ((Group.isUnit (u / v)).map hq.unit).mul hy
    have hxy : hq.unit u * φ.map y = hq.unit v * φ.map x := by
      rw [← he, ← mul_assoc, ← map_mul, mul_div_cancel]
    refine (R.assoc_eq ..).mpr ⟨x, y, ?_, ?_, ?_, ?_⟩
    · exact (φ.comm x) ▸ hx.map Q.α
    · exact (φ.comm y) ▸ hy.map Q.α
    · apply hi
      rw [map_mul, map_mul]
      apply ((Group.isUnit v).map hq.unit).mul_left_inj.mp
      rw [mul_assoc, mul_comm (φ.map x), ← hxy, ← mul_assoc, e, mul_right_comm]
    · have := congrArg Q.α hxy
      rw [map_mul, map_mul, hq.α_unit, hq.α_unit, φ.comm, φ.comm] at this
      exact this
  · intro z
    obtain ⟨x, y, hy, he⟩ := h z
    have hu : IsUnit (R.toAssoc.map y) := R.assoc_isLog.isUnit_iff.mp (by
      rw [α_toAssoc]; exact (φ.comm y) ▸ hy.map Q.α)
    obtain ⟨a, ha⟩ := (hu.dvd : _ ∣ R.toAssoc.map x)
    refine ⟨a, hy.mul_right_inj.mp ?_⟩
    rw [mul_comm _ z, he]
    have := congrArg (φ.push.liftAssoc hq).map ha
    rw [liftAssoc_toAssoc, map_mul, liftAssoc_toAssoc] at this
    exact this.symm

end Prelog.Hom

namespace Deep

variable {s t : ValScale} {X X' : PairScheme} {Y Y' : LogSch}

/-- Clearing denominators among scales. -/
lemma ValPair.clearScale (w : ValPair) (hst : s ≤ t) (z : w.atScale t) :
    ∃ x y, IsUnit (w.inclScale hst y) ∧ z * w.inclScale hst y = w.inclScale hst x := by
  by_cases h : (z : w.K) ∈ w.atScale s
  · exact ⟨⟨_, h⟩, 1, by simp, by rw [map_one, mul_one]; rfl⟩
  have hm := (w.atScale s).mem_or_inv_mem _ |>.resolve_left h
  have hz : (z : w.K) ≠ 0 := fun hz => h (hz.symm ▸ zero_mem _)
  have he : z * w.inclScale hst ⟨_, hm⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hz)
  exact ⟨1, ⟨_, hm⟩, IsUnit.of_mul_eq_one z ((mul_comm ..).trans he), by rw [he, map_one]⟩

namespace ValSite

abbrev logScale (X : PairScheme) (s : ValScale) : PrelogSh (atScale X s) :=
  .invUnits (includeLarge X s)

abbrev scalePL (X : PairScheme) (s : ValScale) : PLRingSh (ValSite X) :=
  (logScale X s).bundle

lemma logScale_isLog (X : PairScheme) (s : ValScale) : (logScale X s).IsLog :=
  PrelogSh.invUnits_isLog _

lemma logScale_injective (X : PairScheme) (s : ValScale) : (logScale X s).Injective :=
  PrelogSh.invUnits_injective _

lemma logScale_cancel (s : ValScale) (p : ValPoint X) : IsCancelMul ((logScale X s).M p) := by
  exact Prelog.invUnits_cancel (p.idx.includeLarge_injective _)

def logInclScale (X : PairScheme) (hst : s ≤ t) :
    (logScale X s).Map (logScale X t) (.ofId (inclScale X hst)) :=
  PrelogSh.invUnitsMap _ _ _ (.id _) (fun _ _ => rfl)

abbrev logIncludeSmall (X : PairScheme) (s : ValScale) :
    (logScale X .small).Map (logScale X s) (.ofId (includeSmall X s)) :=
  logInclScale X s.small_le

lemma logInclScale_strict (X : PairScheme) (hst : s ≤ t) :
    (logInclScale X hst).IsStrict := by
  intro p
  refine .of_clear _ (logScale_isLog X t p) (fun _ _ e =>
    Subtype.ext (p.idx.inclScale_injective hst (congrArg Subtype.val e))) ?_
  intro z
  obtain ⟨x, y, hy, he⟩ := p.idx.clearScale hst ((logScale X t).α p z)
  have hy' : IsUnit (p.idx.includeLarge s y) := hy.map (p.idx.includeLarge t)
  have hx : IsUnit (p.idx.includeLarge t (p.idx.inclScale hst x)) := by
    rw [← he, map_mul]
    exact (PrelogSh.invUnits_unit (includeLarge X t) p z).mul hy'
  exact ⟨⟨x, hx⟩, ⟨y, hy'⟩, (logScale_isLog X t p).isUnit_iff.mp hy, Subtype.ext he⟩

/-- Functoriality in the pair. The stalks are the identity map. -/
def logScaleMap (s : ValScale) (f : X ⟶ X') :
    (logScale X' s).Map (logScale X s) (scaleMap s f) :=
  PrelogSh.invUnitsMap _ _ _ (scaleMap .large f) (fun _ _ => rfl)

lemma logScaleMap_apply (s : ValScale) (f : X ⟶ X') (p : ValPoint X) (m) :
    (logScaleMap s f).map p m = m := rfl

lemma logScaleMap_strict (s : ValScale) (f : X ⟶ X') :
    (logScaleMap s f).IsStrict :=
  fun _ => .of_bijective bijective_id

/-- Groupification is always the group of units in the large ring. -/
def gScaleEquiv (s : ValScale) (p : ValPoint X) :
    (logScale X s).G p ≃* (large X p)ˣ :=
  MulEquiv.ofBijective (PrelogSh.gInvEval (includeLarge X s) p) <|
    PrelogSh.gInvEval_bijective (includeLarge X s) p (p.idx.includeLarge_injective _) fun u => by
      obtain ⟨x, y, hy, he⟩ := p.idx.clearScale s.le_large u.val
      exact ⟨x, y, hy, he.symm⟩

lemma gScaleEquiv_ι (s : ValScale) (p : ValPoint X) (m) :
    gScaleEquiv s p ((logScale X s).ι p m) =
      (PrelogSh.invUnits_unit (includeLarge X s) p m).unit :=
  PrelogSh.gInvEval_ι (includeLarge X s) p m

lemma gScaleEquiv_good (X : PairScheme) (s : ValScale) :
    (logScale X s).gSheets.Map (PrelogSh.units (large X)).sheets (fun p => gScaleEquiv s p) :=
  PrelogSh.good_gInvEval (includeLarge X s)

lemma gScaleEquiv_incl (hst : s ≤ t) (p : ValPoint X) (x) :
    gScaleEquiv t p ((logInclScale X hst).gMap p x) = gScaleEquiv s p x :=
  PrelogSh.gInvEval_natural _ _ (logInclScale X hst) p (RingHom.id _) (fun _ => rfl) x

def gCoord (s : ValScale) (u : ∀ x : X.left, (X.left.Os x)ˣ) : (logScale X s).GRaw :=
  fun p => (gScaleEquiv s p).symm <|
    Units.map (ValPoint.largePt p).evalOs.toMonoidHom (u _)

lemma gScaleEquiv_coord (s : ValScale) (u : ∀ x : X.left, (X.left.Os x)ˣ) (p : ValPoint X) :
    gScaleEquiv s p (gCoord s u p) = Units.map p.largePt.evalOs.toMonoidHom (u _) :=
  (gScaleEquiv s p).apply_symm_apply _

lemma gCoord_incl (hst : s ≤ t) (u : ∀ x : X.left, (X.left.Os x)ˣ) :
    (logInclScale X hst).gRawMap (gCoord s u) = gCoord t u := by
  funext p
  apply (gScaleEquiv t p).injective
  rw [PrelogSh.Map.gRawMap_apply, gScaleEquiv_incl, gScaleEquiv_coord]
  exact gScaleEquiv_coord ..

lemma gCoord_global (s : ValScale) (u : ∀ x : X.left, (X.left.Os x)ˣ)
    (hu : X.left.RegOn Set.univ (fun x => (u x).val)) :
    (logScale X s).gGlobal (gCoord s u) := by
  apply (PrelogSh.gGlobal_invUnits_iff (includeLarge X s)
    (fun p => p.idx.includeLarge_injective _) _).mpr
  change (large X).sheets.Global (fun p => (gScaleEquiv s p (gCoord s u p)).val)
  simp_rw [gScaleEquiv_coord]
  apply Sheets.global_of_wholeAt
  intro p
  exact (regularCenter_large X).wholeAt p (fun x => (u x).val) (hu _ trivial)

end ValSite

/-- Center on a log scheme, using an open input in the trivial locus. -/
structure HasLogCenter (X : PairScheme) (s : ValScale) (Y : LogSch)
    (j : X.left ⟶ Y.X) : Prop extends HasCenter X s j where
  trivialAt (x : X.left) : Y.TrivialAt (j x)

namespace HasLogCenter

open ValSite

variable {j : X.left ⟶ Y.X} {j' : X'.left ⟶ Y'.X}

lemma bigger (h : HasLogCenter X s Y j) (hst : s ≤ t) :
    HasLogCenter X t Y j :=
  ⟨h.toHasCenter.bigger hst, h.trivialAt⟩

lemma pull (h : HasLogCenter X s Y j) (f : X' ⟶ X) :
    HasLogCenter X' s Y (f.left ≫ j) :=
  ⟨h.toHasCenter.pull f, fun x => h.trivialAt (f.left x)⟩

lemma unit (h : HasLogCenter X s Y j) (p : ValPoint X) (m : Y.M (h.geom p)) :
    IsUnit (p.idx.includeLarge s (h.ringMap p (Y.α _ m))) := by
  obtain ⟨a, ha, rfl⟩ := Y.log.exists_regAt m
  change IsUnit (p.idx.includeLarge s (h.ringMap.rawMap (Y.log.raw a) p))
  rw [h.spec_raw p _ (Y.X.regAt_𝒪.mp (PrelogSh.raw_regAt ha)), ← Scheme.pt.eval_pt]
  exact (h.trivialAt p.largePt.support (a _)).map (j.pt p.largePt).evalOs

def logMap (h : HasLogCenter X s Y j) :
    Y.log.Map (logScale X s) h.ringMap :=
  PrelogSh.toInvUnits _ _ _ h.unit

abbrev pl (h : HasLogCenter X s Y j) : Y.PL.Map (scalePL X s) h.geom :=
  h.logMap.bundle

lemma natural_log (h : HasLogCenter X s Y j) (h' : HasLogCenter X' s Y' j')
    (f : X ⟶ X') (g : Y ⟶ Y') (w : j ≫ g.hom = f.left ≫ j') (m : Y'.log.Raw) :
    h.logMap.rawMap (g.rawMap m) =
      (logScaleMap s f).rawMap (h'.logMap.rawMap m) := by
  apply (logScale_injective _ _).raw
  rw [PrelogSh.Map.comm_raw, PrelogSh.Map.comm_raw, LogSch.Hom.comm_raw, PrelogSh.Map.comm_raw]
  exact h.natural_raw h'.toHasCenter f g.hom w _

lemma changeScale_log (h : HasLogCenter X s Y j) (h' : HasLogCenter X t Y j)
    (hst : s ≤ t) (p : ValPoint X) (m : Y.log.Raw) (hm : Y.log.RegAt (h.geom p) m) :
    (logInclScale X hst).rawMap (h.logMap.rawMap m) p = h'.logMap.rawMap m p := by
  apply logScale_injective _ _ p
  exact h.changeScale_raw h'.toHasCenter hst p (Y.log.raw m) (Y.X.regAt_𝒪.mp (PrelogSh.raw_regAt hm))

lemma eval_g (h : HasLogCenter X s Y j) (z : Y.log.GRaw)
    (hz : Y.log.gGlobal z) (p : ValPoint X) :
    gScaleEquiv s p (h.logMap.gRawMap z p) =
      (Y.log.stalk (j p.largePt.support)).gToUnits
        (p.largePt.evalOs.comp (j.mapOs p.largePt.support))
        (fun m => (h.trivialAt _ m).map _) (z _) := by
  have e := Prelog.gToUnits_natural _
    ((includeLarge X s p).comp (h.ringMap p)) (h.unit p)
    (h.logMap.stalk p) (includeLarge X s p) (RingHom.id _)
    (PrelogSh.invUnits_unit (includeLarge X s) p) (fun _ => rfl) (z _)
  refine e.trans (PrelogSh.gToUnits_eq_of_global hz _ _ _ _ (h.unit p) _ ?_)
  intro U x
  have y : j p.largePt.support ∈ U := (h.spec_support p).mem_open U.2 x.down
  refine ⟨⟨y⟩, fun a ha => ?_⟩
  let b := Y.X.𝒪.sheets.mkSec a ha
  have hspec : ((includeLarge X s p).comp (h.ringMap p)) (b.extend (h.geom p)) =
      (p.largePt.evalOs.comp (j.mapOs p.largePt.support)) (b.extend (j p.largePt.support)) :=
    h.spec_raw p b.extend (Y.X.regAt_𝒪.mp (b.regOn_extend x.down))
  rw [b.extend_of_mem x.down, b.extend_of_mem y] at hspec
  exact hspec

lemma gRawMap_of_unit {j : LogSch.units X.left ⟶ Y} (h : HasLogCenter X s Y j.hom)
    {z : Y.log.GRaw} (hz : Y.log.gGlobal z)
    {u : ∀ x : X.left, (X.left.Os x)ˣ}
    (he : j.log.gRawMap z = (LogSch.units X.left).log.rawι u) :
    h.logMap.gRawMap z = gCoord s u := by
  funext p
  apply (gScaleEquiv s p).injective
  rw [h.eval_g z hz, gScaleEquiv_coord]
  let x := (ValPoint.largePt p).support
  exact (Prelog.gToUnits_natural _ _ _ (j.log.stalk x)
    (ValPoint.largePt p).evalOs (RingHom.id _)
    (fun m => (LogSch.trivialAt_units _ x m).map _) (fun _ => rfl) (z _)).symm.trans (by
      change Prelog.gToUnits _ _ _ (j.log.gRawMap z x) = _
      rw [he]
      exact (Prelog.gToUnits_ι ..).trans (Units.ext rfl))

lemma changeScale_g (h : HasLogCenter X s Y j) (h' : HasLogCenter X t Y j)
    (hst : s ≤ t) (z : Y.log.GRaw) (hz : Y.log.gGlobal z) :
    (logInclScale X hst).gRawMap (h.logMap.gRawMap z) = h'.logMap.gRawMap z := by
  funext p
  apply (gScaleEquiv t p).injective
  rw [PrelogSh.Map.gRawMap_apply, gScaleEquiv_incl, h'.eval_g z hz]
  exact h.eval_g z hz p

end HasLogCenter

end Deep

end OAI.NumberTheory.Transcendence
