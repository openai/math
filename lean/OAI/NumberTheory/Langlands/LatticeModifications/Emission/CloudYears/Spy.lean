module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.EyeSquare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirDerived

/-!
# Looking at reservoir packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears

open PIT Supply _root_.CategoryTheory DG Reservoir
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]
    (x : CloudYears K S A) (U : UFrame I) (w : Width) (F : Face) (m : S.Records)
    [Serre.Available.{0}] [Db.Law] [BUP.Law] [U.CI]

local notation "R" w:max => Theme.Show.bill (Years.stage (x.years w) U) F m

abbrev bottom (A : I → Cloud) [∀ i, QLinear (A i).C] (w : Width) (i : I) :=
  ((A i).armor.socket w).H

abbrev spy : (R w).studio.Gauge F.cone .direct (R w).reader.heart :=
  ⟨AF.id _, Heart.stepCoin U (bottom A w)⟩

abbrev glance (p : (R w).edict.Packet) :
    ((x.years w).venue U .direct F m).C.Obj ⥤ (Reservoir.D U A w).Obj :=
  (x.spy U w F m).atEye p

theorem spy_good : (x.spy U w F m).ink.Good 1 :=
  (Heart.stepTails U (bottom A w)).toGood

variable {w} {v : Width} (h : w ≤ v)
local notation "P" => x.pair w v
local notation "d" => dWide U A h
local notation "M" w:max => Studio.Gauge.ink (x.spy U w F m)

lemma spy_link (h : w ≤ v) :
    Nonempty ((M w).up ⋙ (dWide U A h).h ≅ (x.regular U h).incl.inRoll ⋙ (M v).up) :=
  Db.step_up U _ (fun i => Depths.Aperture.widen_scales (A i).C h) (div_pos w.prop v.prop)


lemma eye_square [GammaWidthLaw] {b n} (k : (P).Both U b n F m) :
    PairYears.EyeSquare («P» := P) (F := F) (m := m) (x.spy U w F m) (x.spy U v F m) (d) (x.regular U h) :=
  PairYears.eye_square _ _ _ _ k (x.spy_good ..) (x.spy_good ..) (dWide_shows U A h)

lemma glance_square [GammaWidthLaw] {b n} (k : (P).Both U b n F m) :
    ∀ (p) (_ : (P).Sampled U F m p) ow ob,
    (x.spy U w F m).Ready → (x.spy U v F m).Ready →
    Nonempty (((P).widen U .direct F m).h ⋙ x.glance U v F m ⟨p,ow⟩ ≅
      x.glance U w F m ⟨p,ob⟩ ⋙ (d).h) := by
  intro p hp ow ob f g
  exact (x.eye_square U F m h k).iso p hp ow ob f g (x.spy_link U F m h)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
