module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageBell

/-! The motif for our example. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open _root_.CategoryTheory AG Wall

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
  (hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)

abbrev ground (_hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x) : Ground where
  p := p
  k := k
  periodic := _hp
  n := 2
  npos := by decide
  E := Unit
  σ := σ

abbrev chord : CyclicBell (ground p k hp) where
  a := ⟨[], [], x, y, rfl, rfl⟩
  neutral := by
    intro a _
    change Step.chargeSum [x, y] a = _
    simp [x, y, Step.chargeSum]

variable [ChowBM k] [Biv (Space k)] [Orientation k]

def Fiber : Prop :=
  ∀ {A} {o : (chord p k hp).r.Spark A}
    (b : (chord p k hp).r.Bonfire o) {l : ℕ} (hl : 1 ≤ l),
  ∃ (T : Space k) (f : T ⟶ (b.M.spool hl).special.space),
    (∃ pt, f ≫ (b.M.spool hl).special.base = T.toPt ≫ pt) ∧
    c1 (((b.f.stamp (chord p k hp).z).stamp.pull
      (f ≫ (b.M.spool hl).spIncl ≫ (b.M.spoolMap hl).map)).L) ≠ 0

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
