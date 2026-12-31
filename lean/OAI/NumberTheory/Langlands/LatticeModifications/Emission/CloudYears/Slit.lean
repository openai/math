module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Notch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Keys
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Cast

/-!
# Notching a beam-cut slit at Cloud widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears

open Supply PIT Filter
open scoped Ac
local notation "Win" => {x : ℝ // 0 < x}

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]
    [∀ i, (A i).Central]
    [Serre.Available.{0}]
    (x : CloudYears K S A) {w v : Win} (U : UFrame I)

local notation "P" => x.pair w v
local notation "H" => PairYears.array (P) U

def Kern (w v : Win) (a : PairYears.Endo ((x.pair w v).array U).cat) : Prop :=
  ∀ X h, a.app (((x.pair w v).array U).obj X h) =
    ((x.pair w v).array U).map _ _
      (fun i => ((A i).scalar v ((v : ℝ) - w)).app (X i))

lemma fin (h : w ≤ v) (a : PairYears.Endo (H).cat) (eq : x.Kern U w v a) :
    (P).Fin U (x.slides h) a := by
  refine ⟨fun i => (A i).scalar v ((v : ℝ) - w), eq, .of_forall fun i X => ?_⟩
  exact ((A i).ker_scalar h X).trans ((A i).ker_reduce h X).symm

/-- The step slit of width `w` in width `v`. -/
abbrev slit (U : UFrame I) (A : I → Cloud) [∀ i, QLinear (A i).C] [∀ i, (A i).Central]
    (w v : Win) :=
  Stamen.beamCast U (fun i => ((A i).armor.socket v).H)
    (fun i => (A i).scalar v ((v : ℝ) - w))

lemma kern : x.Kern U w v (slit U A w v) := by
  intro X h
  rfl

lemma notch [NotchLaw] (h : w ≤ v) {b n F m}
    (d : (P).Both U b n F m) (c) (i : (x.keys U F m).Obj) :
    Notch (((x.years v).stage U).bill F m).studio F.cone c (slit U A w v) i
      (((P).widen U c F m).obj (((x.years w).plate U c F m).gen.obj i)) :=
  NotchLaw.slot (x.regular U h) (x.fin U h _ (x.kern U)) d c i

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
