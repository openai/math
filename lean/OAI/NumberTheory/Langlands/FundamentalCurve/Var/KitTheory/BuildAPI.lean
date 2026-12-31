module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Mode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.HasKit.Kit
public import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Stripes

/-!
# Construction of variation blueprint
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open ArithmeticIntersections

class KitTheory : Prop where
  kit {R : Arith} {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]
      [Serre.Available.{0}] [StripeReturn R]
      {t : VTape R G} {m : ℝ} (ht : t.k.Good t.s m)
      {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ} (hw : t.Wave p W a)
      (ha : 1 ≤ a) :
    HasKit (ModeAlg.ofTimeMode p ha) t.s.D (ModeAlg.piOfTimeMode p ha)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
