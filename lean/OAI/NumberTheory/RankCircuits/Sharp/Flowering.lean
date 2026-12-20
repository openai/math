module

public import OAI.NumberTheory.RankCircuits.Sharp.Flourish
public import OAI.NumberTheory.RankCircuits.Sharp.Encoder
public import OAI.NumberTheory.RankCircuits.Sharp.Tripods
public import OAI.NumberTheory.RankCircuits.Scene.Prices
public import OAI.NumberTheory.RankCircuits.Analytic.Local
public import OAI.NumberTheory.RankCircuits.Analytic.Calibration

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Analytic

/-- Fan geometry goal. -/
def FanStep : Prop :=
  MNP → ∃ S T : Scene,
    (∀ (A : Type) [Finite A] [Nonempty A], Nonempty (S.Entropy A)) ∧
    (∀ k, Nonempty (S.Ballast T k)) ∧
    Nonempty (Tripods T) ∧ T.ModularPrices

/-- Pressure goal. -/
def House : Prop :=
  ∀ (S : Scene), S.ModularPrices →
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      ∃ P : Setup K S, Laws P ∧ Harvest P

/-- Finite rectangle rebate goal. -/
def RebateStep : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (S : Scene) (P : Setup F S),
    Laws P → Harvest P → Rebates P

/-- Analytic goal. -/
def AnalyticStep : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (S : Scene) (P : Setup F S),
    Laws P → Harvest P → Rebates P → Gaussian P ∧ Destruction P

/-- Gates goal. -/
def GateStep : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (S : Scene), Tripods S →
        ∀ P : Setup F S, Laws P → Encoder.Engines P C

/-- Protocols goal. -/
def Propagate : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ D : ℝ, 1 ≤ D ∧
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ i : F, i^2 = -1) →
      ∀ (S : Scene) (P : Setup F S),
        Laws P → Harvest P → Gaussian P → Destruction P →
          Encoder.Engines P C → Packets P D ∧ PNT.Effective

theorem flowering (hf : FanStep) (hh : House) (hr : RebateStep)
    (ha : AnalyticStep) (hg : GateStep) (hp : Propagate)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hi : ∃ i : K, i^2 = -1)
    (h : MNP) : Flourish ∧ PNT.Effective := by
  obtain ⟨S,T,e,b,⟨t⟩,p⟩ := hf h
  obtain ⟨C,hC,g⟩ := hg
  obtain ⟨D,hD,d⟩ := hp C hC
  have aux (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (i : ∃ i : F, i^2 = -1) :
      (∃ P : Setup F T, Laws P ∧ Harvest P ∧ Packets P D) ∧ PNT.Effective := by
    obtain ⟨P,l,r⟩ := hh T p F
    obtain ⟨a,f⟩ := ha F T P l r (hr F T P l r)
    obtain ⟨k,n⟩ := d F i T P l r a f (g F T t P l)
    exact ⟨⟨P,l,r,k⟩,n⟩
  exact ⟨⟨S,T,e,b,D,hD,fun F _ _ _ i => (aux F i).1⟩, (aux K hi).2⟩

end OAI.NumberTheory.RankCircuits.Sharp
