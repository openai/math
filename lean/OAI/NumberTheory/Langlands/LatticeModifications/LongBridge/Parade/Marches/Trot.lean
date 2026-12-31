module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Parade.Marches.Solo

/-! Orbit of a seasonal grid. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Parade
open PIT Rees Pane

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

variable {P : Parade E A d} {h : ℚ} {a : A}

namespace Marches
variable (m : P.Marches μ Ω h)
variable [(wheel U p).U.CI] [Strike]
include m

lemma trot (s : Scope μ Ω) (n : ℕ) (j : Steps h)
    {g : Grid} (fit : FitsGrid j g) {i} (hi : i ≤ g.n)
    (y : (p : s.P) → s.R.M (n,p) → P.lane)
    (hy : ∀ p r, Bar (s.cell r) g i (y p r)) :
    Orbit s.V (P.roll Ω h) j (fun p => team fun r => (y p r).ratio) := by
  induction i generalizing y with
  | zero =>
    apply Focus.orbit
    exact m.flash s n j y fun p r => fit.j_eq ▸ (hy p r).start rfl
  | succ i ih =>
    have lt : i < g.n := hi
    obtain ⟨k,hk,k0,kj⟩ := fit.step lt
    let b : Steps h := ⟨k,k0,kj.trans j.2.2⟩
    choose x hx using fun (p : s.P) (r : s.R.M (n,p)) =>
      m.bar (s.cell_le r) j fit lt.le
    choose l hl using fun (p : s.P) (r : s.R.M (n,p)) =>
      m.slit (s.cell_le r) b le_rfl
    exact (ih lt.le x hx).glint (m.flash s n b l hl) fun p =>
      glint_team fun r => m.step (s.cell_le r) lt b hk (hx p r) (hy p r) (hl p r)

end Marches
end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
