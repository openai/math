module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback

/-!
# Assay preparation

At large microscopes a lane supplies an assay. This is internal
to the proof of the Stage API. The cutout isolates geometric constructions
and estimates (in particular trial activation).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Filter EN

class PrepAPI : Prop where
  prepare
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
    (D : Vox R p C)
    {P : Pool} {j : LeafJob h} {l : Lane P j p} {i : Ink P D.geo} :
    Numbers j → D.choir.Valid → D.OnAir h j.x j.m → l.Valid i D.choir →
      Assay j.m i (l.light D.choir D.tuner) l.correction

  numbers
    {Leg : Type} [Fintype Leg] {clk : ClockData Leg}
    (h : Chassis clk) (x : Chip) :
    ∀ᶠ m in comap Micro.M atTop, ∀ l s, Numbers (h := h) ⟨x,m,l,s⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
