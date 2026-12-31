module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Yarn
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Display.TeamFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Flag
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Parade.Marches.Trot
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Fork

/-! Annual finish criterion from any terminal grid table. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Rees Pane

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

variable (s : Scope μ Ω)

namespace Scope

abbrev court (U : UFrame I) (p : Lamps B) := Yarn.court s.R.U U (bulbs p)
abbrev annual (U : UFrame I) (p : Lamps B) := Yarn.lens s.R.U U (bulbs p)
abbrev press (U : UFrame I) (p : Lamps B) := Yarn.press s.R.U U (bulbs p)

theorem ferry (U : UFrame I) (p : Lamps B) : Ferry (S := s.N) (T := s.V) (s.press U p) :=
  ⟨Yarn.press_equiv, Yarn.press_scales⟩

abbrev scene (X : Track E (wheel U p).world) : Track E (s.glow (wheel U p)).world where
  obj v := s.stack (X.obj v)
  map e := s.send (X.map e)

end Scope

namespace Parade
variable {h : ℚ} (P : Parade E A d)

abbrev gate := Display (s.annual U p) (s.scene P.film)

abbrev bound (q : ℕ → Grid) (x : ℝ) (v) :=
  s.foil (fun t r => (P.pi v).bar (s.cell r) (q t.1) (q t.1).n x)

structure Horizon (q : ℕ → Grid) (e : P.gate s) : Prop where
  high (v) : e.hi v = P.bound s q 0 v
  low (v) : e.lo v = P.bound s q d.W v

namespace Marches
variable {P} (m : P.Marches μ Ω h)
variable [(wheel U p).U.CI] [Strike]
include m


lemma finish {X : Steps h → Track E (s.court U p)}
    (openGate : ∀ j : Steps h, ∃ q : ℕ → Grid, (∀ n, FitsGrid j (q n)) ∧
      ∀ e : P.gate s, P.Horizon s q e → Nonempty (e.ratio.Iso (X j))) :
    Carries s.V s.N (P.roll Ω h)
      (fun j => (X j).post (s.ferry U p).back) := by
  apply (s.ferry U p).carries
  intro j
  obtain ⟨q,f,z⟩ := openGate j
  choose l hl using fun (t : s.R.T) (r : s.R.M t) =>
    m.bar (s.cell_le r) j (f t.1) le_rfl
  let D t := Display.stack (l t)
  have orbit (n) : Orbit s.V (P.roll Ω h) j (fun k => (D (n,k)).ratio) :=
    m.trot s n j (f n) le_rfl _ (fun k => hl (n,k))
  have fit : Track.Fits s.R.U (fun t => (D t).ratio) :=
    fun v => ⟨_, .of_forall fun t => (orbit t.1).bound t.2 v⟩
  let g : P.gate s := Yarn.fold D fit
  refine ⟨_,fit,orbit,z g ?_⟩
  constructor
  · intro v
    refine (Yarn.fold_hi D fit v).trans (congrArg _ (funext fun t => ?_))
    exact (Display.stack_hi ..).trans (congrArg _ (funext fun r => (hl t r).high v))
  · intro v
    refine (Yarn.fold_lo D fit v).trans (congrArg _ (funext fun t => ?_))
    exact (Display.stack_lo ..).trans (congrArg _ (funext fun r => (hl t r).low v))

end Marches
end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
