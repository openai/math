module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel

/-!
# Width request for peak economics

Part of the alignment of the actual badge palette with the joint
peak geometry. The hub threshold is available in the *same*
color in each of the two slots. No positivity condition on each
individual width is imposed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Supply ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {q : Nat.Primes} {l : S.Scope q} {y : ℕ → S.QuakeShape}
  {s : Spire l} {Ω : Mask S}
  (t : Terrain l y)

open Classical in
def supply {f : Face} (u : S.clock.Color) (x : f → ℝ) (slot : ℕ) : ℝ :=
  ∑ a : f, if a.val.1 = slot ∧ t.sched.color a.val = u then x a else 0

structure Turn (f : Face) (e : Eagle s Ω) (paint : ((f → ℝ) × ℝ) →ₗ[ℝ] S.clock.PeakWidth)
    : Prop where
  valid : e.Valid
  panels : 0 < S.clock.totalDim
  positive (i : S.clock.Panel) : 0 < S.clock.dim i
  ap (x j) : ap (paint (x,j)) = j
  total (x j) : total (paint (x,j)) = S.clock.bleed (t.sched.paint f x)
  hub : ∃ u, S.clock.Spans q (s.q.shape.order false) u s.w ∧
    ∀ x j, 0 ≤ x → 0 < j → e.O.wide (paint (x,j)) →
      j < S.clock.fuel u s.w * min (supply t u x s.x) (supply t u x s.y)

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
