module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close

/-! # Actual exchange, corner agreement (API) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

variable {p : ℕ} {K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

/-- A witness separating two tags. No optimality required.
The corresponding loss is `-Real.log ‖t‖`. -/
structure Separates (γ α : Tag p K) (t : unitBall K) : Prop where
  ne : t ≠ 0
  mem : WittVector.teichmuller p t ∈ Ideal.span {γ.α, α.α}

theorem Separates.symm {γ α : Tag p K} {t : unitBall K}
    (h : Separates γ α t) : Separates α γ t :=
  ⟨h.ne, Set.pair_comm γ.α α.α ▸ h.mem⟩

structure ActualKit : Prop where
  corner
    {p n : ℕ} {K E : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p] {γ α : Tag p K} {t : unitBall K}
    (h : Separates γ α t) {x y : Step n E}
    {X X' Y Y' Z Z' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
    (hY : x.Modifies γ.z X Y) (hZ : y.Modifies α.z X Z)
    (hY' : x.Modifies γ.z X' Y') (hZ' : y.Modifies α.z X' Z')
    {s : ℝ} (hs : -Real.log ‖t‖ < s)
    (hYY' : Coset.Close (Tags.depth p K s) Y Y')
    (hZZ' : Coset.Close (Tags.depth p K s) Z Z') :
    Coset.Close (Tags.depth p K (s - -Real.log ‖t‖)) X X'
  corner_eq
    {p n : ℕ} {K E : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p] {γ α : Tag p K} {t : unitBall K}
    (h : Separates γ α t) {x y : Step n E}
    {X X' Y Z : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
    (hY : x.Modifies γ.z X Y) (hZ : y.Modifies α.z X Z)
    (hY' : x.Modifies γ.z X' Y) (hZ' : y.Modifies α.z X' Z) :
    X = X'
  square
    {p n : ℕ} {K E : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p] {γ α : Tag p K} {t : unitBall K}
    (h : Separates γ α t) {x y : Step n E}
    [CompleteSpace K] (hx : x.rank = 1) (hy : y.rank = 1)
    (g : Gauge n E (WittVector p (unitBall K))) :
    ∃ a b c, (Square.mk g a b c).Valid x y γ.α α.α
  exchange
    {p n : ℕ} {K E : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p] {γ α : Tag p K} {t : unitBall K}
    (h : Separates γ α t) {x y : Step n E}
    [CompleteSpace K] (hx : x.rank = 1) (hy : y.rank = 1)
    {X Y Z : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
    (hX : x.Modifies γ.z X Y) (hY : y.Modifies α.z Y Z) :
    ∃! Y', y.Modifies α.z X Y' ∧ x.Modifies γ.z Y' Z

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
