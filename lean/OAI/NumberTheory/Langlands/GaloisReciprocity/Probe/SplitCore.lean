module

public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.Param.RatEuler
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.Lines
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliTheorem
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Factory
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.FieldClaims
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.HasSt
public import OAI.NumberTheory.Langlands.Roll.Play
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SpotlightDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire
public import OAI.ArithmeticGeometry.Langlands.Sen.CycloUpperAPI

import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Glass
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SeedAcquire
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Smoke
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SplitConclusion
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.WireUp
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Compare
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Ventilate
import OAI.NumberTheory.Langlands.BlochKato.Cal.WiringClosure
import OAI.NumberTheory.Langlands.BlochKato.Assay.AssayLaw
import OAI.NumberTheory.Langlands.BlochKato.Assay.Tickets
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.LocalWeil.WeilClosure

/-!
# Conditional conclusion of Probe

Covers both halves of the probe comparison:
* paid scripts & SW engine → explicit formula budget inequality
* this inequality → equilibrium bounds, split-local trace.

Parameters here still include the arithmetic price and reel/theater production
inputs, besides arithmetic/reciprocity background.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands BlochKato

open GlobalLanglandsGroup

theorem split_core
    [PeriodRings] [LocalWDData]
    [GeoAPI] [IndFrobAPI] [WeightConjugation] [GeoWeightPurity]
    [LocalWDTheory] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy] [Sen.CycloUpperAPI]
    [Annuli.Pricer] [Annuli.AnnuliTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K]
    [LocCompatible K] [LocSM1 K] [LocMackey K] [HasSt K]
    [ArchAPI K] [SatakeAPI K] [LiftAPI K] [Lines K] [WeakBase K] [BackwardZero K]
    [Acquire K] [PrintFactory K]
    {O : Origins K} {R : Roll K}
    (hp : R.Play Param.ratEuler)
    (hs : Spotlight O R) :
    FaceBound K ∧ SplitTrace K := by
  let := smolderAPI
  let := glass
  let := plant_acquire K
  let := Cal.Hearing.proved
  let := Assay.law
  let := Assay.criterion
  let := Vent.ventilate
  let := ParamFamily.eulerTheory
  let := LocalWeil.indFiniteAPI
  let : Comparison K (fun P => (P.comp (π K)).locFamily.euler) := comparison hp hs
  exact split_of_comparison K

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
