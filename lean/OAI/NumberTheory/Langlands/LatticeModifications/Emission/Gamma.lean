module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Flat
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ruler
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
public import OAI.NumberTheory.Langlands.AF.InRoll

/-!
# Gamma widening at packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply _root_.CategoryTheory DG Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]

local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m

namespace PairYears

variable (P U F m)

abbrev resize (c) := (P.yr.plate U c F m).resize (P.wide.plate U c F m)

/-- Common packet through calibrated ruler; meet the venue and enter the wider bill test. -/
def Sampled (p : Sheet (P.yr.machine m).N Idle) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (s : Lab.Stencil σ F)
    (r : Ruler (P.yr.machine m) Idle (Line ℚ d)),
    r.Calibrated (W).edict s ∧ r.Calibrated (B).edict s ∧
      s.route.Enters (Lab.orthant σ) (W).test.cone ∧
      (∃ z ∈ upper, s.route z ∈ F.cone.tube) ∧ ∃ t, r.sheet t = p

/-- Paired assay comparison. Reader heart inclusion is determined by the slides. -/
def GammaWidth (h : P.Regular U r s) : Prop :=
  ∀ (p : Sheet (P.yr.machine m).N Idle), P.Sampled U F m p →
  ∀ ow ob
    (Y : Mint (W).reader.heart) (Z : Mint (B).reader.heart), Y.Good 1 → Z.Good 1 →
  ∀ (y : (W).studio.Sightline F.cone .direct Y)
    (z : (B).studio.Sightline F.cone .direct Z)
    (φ : Z.metal.C ⟶ Y.metal.C), φ.Shows Z.metal.price Y.metal.price r →
  ∀ a : Z.up ⋙ φ.h ≅ h.incl.inRoll ⋙ Y.up,
  let Γ := (W).studio.seen F.cone .direct Y ⟨p,ow⟩
  let Γ' := (B).studio.seen F.cone .direct Z ⟨p,ob⟩
  ∃ e : (P.widen U .direct F m).h ⋙ Γ ≅ Γ' ⋙ φ.h, ∀ i live,
    Γ.map ((P.resize U F m .direct).app i) ≫
        e.hom.app ((P.yr.plate U .direct F m).gen.obj i) ≫
        (φ.h.mapIso (z.iso i ⟨p,ob⟩ live) ≪≫ a.app _).hom =
      (y.iso i ⟨p,ow⟩ live).hom ≫ Y.up.map (h.raw (m := m) ((W).plate i p))

end PairYears

class GammaWidthLaw : Prop where
  gamma [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
      {P : PairYears K S} {U : UFrame I} {r s}
      (h : P.Regular U r s) {b n F m} :
    P.Both U b n F m → P.GammaWidth U F m h

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
