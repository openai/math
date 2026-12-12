module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadSubquotients
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalTensorOperations
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PrimitivePeriodFamilies
import OAI.NumberTheory.Transcendence.IteratedPeriods.PresentationOperations
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Local presentations of marked period systems

The systems on the universal cover have horizontal comparison,
mixed Hodge fibers, and local presentations from the prescribed
primitive families. These conditions are preserved under split
subquotients, tensor operations, and comparison frame changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

open Groups Matrix Filter FieldDifferentials

variable {W : MarkedSpread}
variable {n : Type} [DecidableEq n] [Fintype n] {m : Type} [DecidableEq m] [Fintype m]

theorem exists_lift_analyticDisk (W : MarkedSpread) (γ : AnalyticDisk W.E W.A) :
    ∃ t : ℂ → W.Cover, ContinuousAt t 0 ∧ ∀ᶠ z in nhds 0, W.pointAt (t z) = γ.point z :=
  AnalyticDisk.exists_lift (s := W.locus) W.P.val W.coord_injective (fun p => ⟨p, rfl⟩) W.π W.coord_pointAt
    W.surjective W.isCoveringMap.isLocalHomeomorph γ

namespace System

def zero [IsEmpty n] : W.System n := ⟨fun _ => RSys.trivialSys .., 0⟩

def unit : W.System Unit := ⟨fun _ => RSys.unit .., 0⟩

def tate : W.System Unit := ⟨fun _ => archTate _, 0⟩

variable (S : W.System n) (T : W.System m)

def sum : W.System (n ⊕ m) :=
  ⟨fun t => (S.fiber t).sum (T.fiber t), fromBlocks S.connection 0 0 T.connection⟩

def tensor : W.System (n × m) :=
  ⟨fun t => (S.fiber t).tens (T.fiber t), tensorConnection S.connection T.connection⟩

def dual : W.System n :=
  ⟨fun t => (S.fiber t).dual, -S.connectionᵀ⟩

def reindex (e : n ≃ m) : W.System m :=
  ⟨fun t => (S.fiber t).reindex e, Matrix.reindex e e S.connection⟩

/-- Change of frames; b, d go from old to new coordinates. -/
def changeFrames (b : GL n ℂ) (d : GL n W.A) : W.System n :=
  ⟨fun t => (S.fiber t).changeFrames b (GeneralLinearGroup.map (W.pointAt t).toRingHom d),
   rightMulDifferentials (leftMulDifferentials d.val S.connection - d.val.map (KaehlerDifferential.D W.E W.A)) (d⁻¹).val⟩

variable {S T}

lemma IsComparisonMorphism.respects {b d} (h : S.IsComparisonMorphism T b d) :
    RespectsPeriodRealizations W.pointAt S.fiber T.fiber b d :=
  fun _ => ⟨h.hom _, h.dR _⟩

lemma IsComparisonMorphism.of_respects {b d}
    (v : IsHorizontalOnDisks W.pointAt (fun t => (S.fiber t).P.val) S.connection)
    (w : IsHorizontalOnDisks W.pointAt (fun t => (T.fiber t).P.val) T.connection)
    (h : RespectsPeriodRealizations W.pointAt S.fiber T.fiber b d) : S.IsComparisonMorphism T b d where
  hom t := (h t).1
  dR t := (h t).2
  connection := v.commutes w W.exists_lift_analyticDisk (fun _ => Units.isUnit _) b d fun t =>
    ((RSys.dR_eq_iff ..).mp (h t).2).symm

theorem isHorizontalHodgeSystem_unit : (unit : W.System Unit).IsHorizontalHodgeSystem :=
  ⟨.const _, fun _ => RSys.unit_isMHS ..⟩

theorem isHorizontalHodgeSystem_tate : (tate : W.System Unit).IsHorizontalHodgeSystem :=
  ⟨.const _, fun _ => (archTate_tateAction _).isMHS⟩

theorem projects_of_empty [IsEmpty m] (S : W.System n) (T : W.System m) :
    S.Projects T := by
  refine ⟨0, 0, ⟨fun _ => RSys.isHom_zero .., fun _ => ?_, fun i => isEmptyElim i⟩,
    fun _ => ⟨0, funext fun i => isEmptyElim i⟩, 0, ?_⟩ <;>
    exact Matrix.ext fun i => isEmptyElim i

namespace IsHorizontalHodgeSystem

theorem empty [IsEmpty n] (S : W.System n) : S.IsHorizontalHodgeSystem where
  horizontal _ _ _ _ i := isEmptyElim i
  mhs t := by
    obtain ⟨_, _, h, surj, _⟩ := projects_of_empty unit S
    exact (isHorizontalHodgeSystem_unit.mhs t).of_epi (h.hom t) surj

theorem sum (v : S.IsHorizontalHodgeSystem) (w : T.IsHorizontalHodgeSystem) : (S.sum T).IsHorizontalHodgeSystem :=
  ⟨v.horizontal.sum w.horizontal, fun t => (v.mhs t).sum (w.mhs t)⟩

theorem tensor (v : S.IsHorizontalHodgeSystem) (w : T.IsHorizontalHodgeSystem) : (S.tensor T).IsHorizontalHodgeSystem :=
  ⟨v.horizontal.tens w.horizontal, fun t => (v.mhs t).tens (w.mhs t)⟩

theorem dual (v : S.IsHorizontalHodgeSystem) : S.dual.IsHorizontalHodgeSystem :=
  ⟨v.horizontal.dual _, fun t => (v.mhs t).dual⟩

theorem reindex (v : S.IsHorizontalHodgeSystem) (e : n ≃ m) : (S.reindex e).IsHorizontalHodgeSystem where
  mhs t := (v.mhs t).subquotient ((S.fiber t).reindex_subquotient e)
  horizontal γ f hc he i j := by
    have h : (S.reindex e).connection.map γ.contractDifferential * ((S.reindex e).fiber (f 0)).P.val =
        Matrix.reindex e e (S.connection.map γ.contractDifferential * (S.fiber (f 0)).P.val) := by
      exact submatrix_mul_equiv (S.connection.map γ.contractDifferential) (S.fiber (f 0)).P.val e.symm e.symm e.symm
    rw [h]
    exact v.horizontal γ f hc he (e.symm i) (e.symm j)

end IsHorizontalHodgeSystem

variable {b : GL n ℂ} (d : GL n W.A)

lemma changeFrames_respects (hb : IsRationalPoint ℚ b) :
    RespectsPeriodRealizations W.pointAt S.fiber (S.changeFrames b d).fiber b.val d.val :=
  fun _ => ⟨RSys.isHom_changeFrames hb (isRationalPoint_top _), RSys.dR_changeFrames ..⟩

lemma IsHorizontalHodgeSystem.changeFrames (v : S.IsHorizontalHodgeSystem) (hb : IsRationalPoint ℚ b) :
    (S.changeFrames b d).IsHorizontalHodgeSystem where
  mhs t := (v.mhs t).of_epi (changeFrames_respects d hb t).1 (msurj_gl _)
  horizontal := v.horizontal.epi (fun _ => Units.isUnit _) (fun _ => Units.isUnit _) b.val _ _
    d.mul_inv fun t => ((RSys.dR_eq_iff ..).mp (changeFrames_respects d hb t).2).symm

lemma IsHorizontalHodgeSystem.arrow_changeFrames (v : S.IsHorizontalHodgeSystem) (hb : IsRationalPoint ℚ b) :
    S.IsComparisonMorphism (S.changeFrames b d) b.val d.val :=
  .of_respects v.horizontal (v.changeFrames d hb).horizontal (changeFrames_respects d hb)

end System

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix MarkedSpread

variable {W : MarkedSpread}
  {n : Type} [DecidableEq n] [Fintype n] {m : Type} [DecidableEq m] [Fintype m]

inductive ChartCollection.withTate (B : ChartCollection) : ChartCollection
  | op {W : MarkedSpread} {n : Type} [DecidableEq n] [Fintype n]
    {S : W.System n} (h : B S) : B.withTate (S.sum System.tate)

/-- Upper kiosk using local words. -/
def presentedCharts (R : SystemRecipe) : ChartCollection := fun {W} {_} _ _ S =>
  S.IsHorizontalHodgeSystem ∧ LocalPeriodPresentation (primitivePeriodFamilies R) W.pointAt S.fiber

variable {R : SystemRecipe} {B : ChartCollection}

namespace presentedCharts

open System

variable {S : W.System n} {T : W.System m}

lemma unit : presentedCharts R (System.unit : W.System Unit) := ⟨isHorizontalHodgeSystem_unit, .unit _⟩

lemma tate : presentedCharts R (System.tate : W.System Unit) := ⟨isHorizontalHodgeSystem_tate, .tate _⟩

lemma embeds (k : presentedCharts R T) (v : S.IsHorizontalHodgeSystem) (h : S.Embeds T) : presentedCharts R S := by
  obtain ⟨_, _, a, hi, hs⟩ := h
  exact ⟨v, k.2.sub a.respects hi hs⟩

lemma projects (h : presentedCharts R S) (w : T.IsHorizontalHodgeSystem) (k : S.Projects T) : presentedCharts R T := by
  obtain ⟨_, _, a, hi, hs⟩ := k
  exact ⟨w, h.2.quot a.respects hi hs⟩

lemma of_splitSubquotient (k : presentedCharts R T) (h : S.IsSplitSubquotient T) : presentedCharts R S := by
  obtain ⟨_, _, _, _, v, i, q⟩ := h.span
  exact (k.embeds v i).projects h.valid q

lemma empty [IsEmpty n] (S : W.System n) : presentedCharts R S :=
  unit.projects (.empty _) (projects_of_empty _ _)

lemma sum (h : presentedCharts R S) (k : presentedCharts R T) : presentedCharts R (S.sum T) :=
  ⟨h.1.sum k.1, h.2.sum k.2⟩

lemma tensor (h : presentedCharts R S) (k : presentedCharts R T) : presentedCharts R (S.tensor T) :=
  ⟨h.1.tensor k.1, h.2.tens k.2⟩

lemma dual (h : presentedCharts R S) : presentedCharts R S.dual :=
  ⟨h.1.dual, h.2.dual⟩

lemma reindex (h : presentedCharts R S) (e : n ≃ m) : presentedCharts R (S.reindex e) :=
  ⟨h.1.reindex e, h.2.reindex e⟩

lemma changeFrames (h : presentedCharts R S) {b : GL n ℂ} (hb : IsRationalPoint ℚ b) (d) :
    presentedCharts R (S.changeFrames b d) :=
  h.projects (h.1.changeFrames d hb) ⟨_, _, h.1.arrow_changeFrames d hb, msurj_gl _, _, d.mul_inv⟩

lemma twist (h : presentedCharts R S) (a : ℤ) : presentedCharts R (S.tateTwist a) :=
  ⟨h.1.twist _, h.2.tateTwist _⟩

theorem withTate (h : B ≤ presentedCharts R) : B.withTate ≤ presentedCharts R := by
  intro _ _ _ _ _ k
  cases k with
  | op s => exact (h _ _ _ _ _ s).sum tate

theorem twists (h : B ≤ presentedCharts R) : B.twists ≤ presentedCharts R := by
  rintro _ _ _ _ _ ⟨_, _, s, rfl⟩
  exact (h _ _ _ _ _ s).twist _

theorem certified (h : B ≤ presentedCharts R) : B.certified ≤ presentedCharts R := by
  rintro _ _ _ _ _ ⟨_, _, _, _, t, k⟩
  exact (twists h _ _ _ _ _ t).of_splitSubquotient k

end presentedCharts
end OAI.NumberTheory.Transcendence.IteratedPeriods
