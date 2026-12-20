module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Occurs
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT


open Filter
open scoped Classical

class Dihedral : Prop where
  occurs {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) (two : t.d = 2) (tc : AllComplex K)
    (χ : (Ade L)ˣ →* ℂ) (cont : Continuous χ) (fin : (Set.range χ).Finite)
    (prin : ∀ a, χ (Ade.diagU a) = 1)
    (nt : ∃ u, t.NAU u = 1 ∧ χ u ≠ 1)
    (res : ∀ᶠ p in cofinite, ∀ v : Spot K (some p),
      χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1) :
    ∃ S ∈ (cofinite : Filter Nat.Primes), ∃ z : Tones K,
      Occurs S 1 z ∧
      ∀ p ∈ S, ∀ (v : Spot K (some p)) (w : Spot L (some p)), w.under t.i = v →
        z p v = if t.Split v then χ w.P + (χ w.P)⁻¹ else 0

end OAI.NumberTheory.RankCircuits.LT
