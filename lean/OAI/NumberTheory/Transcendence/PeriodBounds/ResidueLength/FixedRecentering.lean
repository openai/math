module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.StabilizationTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.GlobalShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FiniteLevel

/-!
# Pinning a recentering

*Arithmetic estimates* H2, H4c and K. Interface to the arena realization (MetricCompletion.Registry).
`ShiftRealization` identifies young state spaces in the same system; events
after replica completion in `room`, with primary templates at bottom zero.
The spaces therefore have the concrete meaning given by that construction,
while abstract clients can use the API of `Glow`.
`SynchronizedShift` adds the full recentering map and a realization filter in which any
finite collection of tests can be solved simultaneously at *every* sufficiently
large replica level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Reel Filter
open scoped Alphabet NNReal

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy]
  [Fact (FlagTests.FlagTemplateLaws F.C)] [∀ X, WSpace (Dome F.C F.Bin X)] [PreservesInterpolation (Dome F.C F.Bin)]
  {X Y : Type} [Alphabet X] [Alphabet Y]

structure ShiftRealization (A : Arena) where
  G : Glow A
  showIn (X : Type) [Alphabet X] : G X ≃ᵢ F.room (F.fresh X)
  inside (X : Type) [Alphabet X] : WMap (showIn X)
  tensor {X Y : Type} [Alphabet X] [Alphabet Y] (x : G X) (y : G Y) :
    showIn _ (x ⊠ y) = run (F.freshZip X Y) (showIn X x ⊠ showIn Y y)

  perm {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (x : G X) :
    showIn Y (run e x) = run (F.freshMap e) (showIn X x)
  heat (X : Type) [Alphabet X] {t : ℝ} (ht : 0 ≤ t) :
    showIn X (G.tile X t) = F.tile X 0 t

abbrev sheet (n : ℕ) (X : Type) [Alphabet X] (t : ℝ) := F.flask n X 0 t

structure SynchronizedShift (A : Arena) [A.Fold] extends F.ShiftRealization A where
  w : G.Stream
  sync {X : Type} [Alphabet X] [AddCommGroup X] (n : ℕ) (T : ℝ≥0) (x : A (X × X)) :
    showIn X (w.send T (Arena.refold n x)) =
      emit (Nat.zero_le n) (run (invG (F.freshZip X X)) (showIn _ (w.send T x)))
  season : G.Season F (Dome F.C F.Bin)
  promises : season.FiniteCompatibility F.sheet
  /-- Exact models — e.g. fixed arbitrary finite template endpoints —
  may be used as-is in tests. -/
  exact_play {X : Type} [Alphabet X] (x : G X)
      (a : ∀ n, Dome F.C F.Bin (F.page n X))
      (h : ∀ n, F.Paint n (fun _ => a n) (showIn X x)) :
    season.Plays x (fun c => a c.n)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
