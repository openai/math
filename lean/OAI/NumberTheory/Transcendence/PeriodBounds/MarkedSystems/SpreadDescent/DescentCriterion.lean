module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# A descent criterion

For *Arithmetic estimates* §8: an invariant tested only at conjugates of the anchor,
including rationality, yields one on the spread after refinement.

Uses/adapts existing project throughout, e.g. arithmetic transport,
system subspaces. With continuity in the markings as a hypothesis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix Groups Arith.Local

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- Arithmetic transport along a field conjugacy. -/
def ArithmeticSystem.wind (X : ArithmeticSystem p H n) (s t : H.Mark) (σ : GalC)
    (c : ∀ a, σ (H.loc s a) = H.loc t a) : GL n ℚ_[p] :=
  X.tr s t (H.via σ.toRingHom c)

abbrev ArithmeticSystem.windC (X : ArithmeticSystem p H n) (s t : H.Mark) (σ : GalC)
    (c : ∀ a, σ (H.loc s a) = H.loc t a) : GL n ℂ :=
  GeneralLinearGroup.map (stdEmb p) (X.wind s t σ c)

class Drift : Prop where
  sub {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K}
      {n : Type} [DecidableEq n] [Fintype n] {X : HodgeSystem p D n}
      (hX : ∀ z, Continuous (fun s => ((X.fiber s).action z).val))
      {L : Submodule ℂ (n → ℂ)}
      (h : ∀ t σ c, (X.fiber t).IsSub (glSub (X.windC D.zero t σ c) L)) :
    ∃ (D' : Desk K) (e : D ≤ D'), (X.pull (Desk.arrow e)).IsSub L

  hom {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K}
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : HodgeSystem p D n} {Y : HodgeSystem p D m}
      (hX : ∀ z, Continuous (fun s => ((X.fiber s).action z).val))
      (hY : ∀ z, Continuous (fun s => ((Y.fiber s).action z).val))
      {f : Matrix m n ℂ}
      (h : ∀ t σ c, (X.fiber t).IsHom (Y.fiber t)
        ((Y.windC D.zero t σ c).val * f * ((X.windC D.zero t σ c)⁻¹).val)) :
    ∃ (D' : Desk K) (e : D ≤ D')
      (g : (X.pull (Desk.arrow e)).Map (Y.pull (Desk.arrow e))),
      g.β.map (algebraMap ℚ ℂ) = f

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
