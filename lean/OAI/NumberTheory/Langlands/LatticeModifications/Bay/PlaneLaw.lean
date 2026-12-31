module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Yew
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.SameBall

/-!
The centered chord price test: sweep a ball at the root, holding the
contact depth t fixed; interpolate threshold on this window for the pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Supply Custodian PIT

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {q : Nat.Primes} {l : S.Scope q} {s : Spire l}

open Classical in
def plane (s : Spire l) (side : Bool) (a : Mask S) (Z : Set s.q.Pair)
    (t F h u : ℝ) (x : s.Pair) : ℝ :=
  (if (∃ g ∈ a, x.1.Link x.2 s.w t g) ∧
    (∃ z ∈ Z, Gold.SameBall s.q (if side then x.2 else x.1) z h)
    then F else 0) + u

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}

def PlaneLaw (r : PIT.Station I) (D : Deck r.U) (z : Booklet h b s.Pair) : Prop :=
  ∀ side a Z t F, 0 < t → 0 ≤ F →
  ∀ {x y u v θ : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ u → 0 ≤ v → θ ∈ Set.Icc 0 1 →
    let k := plane s side a Z t F
    let A := k x u ⊔ k y v
    ∀ᶠ i in r.U.f, ∀ α, ok r D i α →
      (reg D z i α).gain A (A ⊔ k ((1 - θ) * x + θ * y) ((1 - θ) * u + θ * v)) = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
