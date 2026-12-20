module

public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

class Post : Prop where
  index {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}
      (h : w.under t.i = v) :
    (t.NSpotU h).range.index = t.stretch v
  unit {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}
      (h : w.under t.i = v) (good : Good L p)
      (x : v.F) (hx : ‖x‖ = 1) :
    ∃ y : w.F, t.NSpot h y = x ∧ ‖y‖ = 1

class Global : Prop where
  isOpenMap {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) : IsOpenMap t.NAU

  hasse {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) (x : K)
      (h : ∀ r, ∃ y, t.NB r y = B.diag r x) :
    ∃ y, t.N y = x

  normCharacter {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) :
    ∃ χ : (Ade K)ˣ →* ℂ,
      Continuous χ ∧
      (∀ a, χ (Ade.diagU a) = 1) ∧
      (∀ y, χ (t.NAU y) = 1) ∧
      (∀ x, χ x ^ t.d = 1) ∧
      ∃ x, χ x ≠ 1

  hasseIdele {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) (x : Kˣ)
      (h : ∃ y, t.NAU y = Ade.diagU x) :
    ∃ y, t.NU y = x

  trivial {K : Type} [Field K] [NumberField K]
      (χ : (Ade K)ˣ →* ℂ)
      (cont : Continuous χ) (fin : (Set.range χ).Finite)
      (prin : ∀ a, χ (Ade.diagU a) = 1)
      (u : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), χ v.P = 1)
      (x) :
    χ x = 1

  dirichlet {K : Type} [Field K] [NumberField K]
      (tc : AllComplex K)
      (x : (Ade K)ˣ)
      (U : Set (Ade K)ˣ) (hU : U ∈ 𝓝 1) :
    ∃ᶠ p in cofinite, ∃ v : Spot K (some p), v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), ∃ u ∈ U,
        Ade.diagU a = v.P * x * Ade.postU none z * u

  artin {K : Type} [Field K] [NumberField K]
      (tc : AllComplex K) (a : Emb K)
      (χ : MulAction.stabilizer GQ a →* ℂ)
      (cont : Continuous χ) (fin : (Set.range χ).Finite) :
    ∃ θ : (Ade K)ˣ →* ℂ,
      Continuous θ ∧ (Set.range θ).Finite ∧
      (∀ y, θ (Ade.diagU y) = 1) ∧
      ∀ᶠ p in cofinite, ∀ g : GQ,
        let v := Spot.of (some p) (g • a)
        ∃ h, θ v.P = χ ⟨g⁻¹ * loc p (frob p) ^ v.deg * g, h⟩

  tri {L : Type} [Field L] [NumberField L]
      (t : Flight ℚ L) (d : t.d = 2)
      (hs : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
        t.Split v ↔ p.val % 3 = 1)
      (χ : (Ade ℚ)ˣ →* ℂ) (cont : Continuous χ)
      (prin : ∀ a, χ (Ade.diagU a) = 1)
      (norm : ∀ y, χ (t.NAU y) = 1)
      (nontriv : ∃ x, χ x ≠ 1) :
    χ (Ade.postU none (-1)) = -1 ∧
    ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      χ v.P = if t.Split v then 1 else -1
