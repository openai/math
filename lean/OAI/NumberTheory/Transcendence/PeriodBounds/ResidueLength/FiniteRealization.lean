module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Registry
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word

/-!
# Finite-bottom realization

*Arithmetic estimates* H2 and H4c. Main package.
Pulls the imprint and season (including finite test relations);
includes the fee rule for shifting and the digit-step estimate in
D units and signal units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FiniteBottom

open OAI.NumberTheory.Transcendence.Schanuel.Circuit SurfaceEnergy SurfaceMetric
open scoped Alphabet NNReal

variable [GlobalRecentering] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

structure Details : Prop where
  shift {X : Type} [Alphabet X]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (h : Legal P) (a : ι → F.A X) (t : ℝ) :
    fee P (fun i => F.A.shift (a i) t) = fee P a
  bands {ι : Type} [Finite ι] {B L H : DigitBand ι} (p : B.Parts L H)
    {X : Type} [Alphabet X] [AddCommGroup X] (e : Labels B ≃+ X)
    {T : ℝ≥0} {l h : ℝ} (al : l ∈ Set.Icc 0 (T:ℝ)) (ah : h ∈ Set.Icc 0 (T:ℝ)) :
    let d := dist
      (F.ink.w.send T (run e.toEquiv
        (run p.split.symm (F.A.anchor (Labels L) l ⊠ F.A.anchor (Labels H) h))))
      (run e.toEquiv (F.G.bilevel p.split l h))
    d ≤ 2*(T:ℝ)*√(Nat.card ι * Real.log 2) ∧
      (0 < T → 1 < F.k →
       d / (T * √(Real.log F.k)) ≤
         2*√(Nat.card ι * Real.log 2) / √(Real.log F.k))
  literal {X : Type} [Alphabet X] (b : Dome F.C F.Bin (F.page 0 X)) :
    ∃ (a : ∀ n, Dome F.C F.Bin (F.page n X)) (x : F.G X),
      a 0 = b ∧
      (∀ n, a (n+1) = run (F.nextG n X) (a n ⊠ a n)) ∧
      (∀ n, F.Paint n (fun _ => a n) (F.ink.showIn X x)) ∧
      F.ink.season.Plays x (fun c => a c.n)

def TheoremStatement : Prop :=
  GlobalRecentering ∧ Arena.Facts ∧
    (∀ [GlobalRecentering] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)], Details F)

end OAI.NumberTheory.Transcendence.PeriodBounds.FiniteBottom
