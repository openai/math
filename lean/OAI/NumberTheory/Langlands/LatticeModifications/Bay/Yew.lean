module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stencil

/-! A price interpolation witness for charging unary fees on hits. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Supply Custodian PIT

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {q : Nat.Primes} {l : S.Scope q} {s : Spire l}

open Classical in
def yew (s : Spire l) (side : Bool) (a : Mask S) (f : s.q.Pair → ℝ)
    (t v : ℝ) (x : s.Pair) : ℝ :=
  (if t ≤ 0 ∨ ∃ g ∈ a, x.1.Link x.2 s.w t g then f (if side then x.2 else x.1) else 0) + v

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}

def YewLaw (r : PIT.Station I) (D : Deck r.U) (z : Booklet h b s.Pair) : Prop :=
  ∀ side a f, SmallFee f →
  ∀ {x y u v t : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ u → 0 ≤ v → t ∈ Set.Icc 0 1 →
    let k := yew s side a f
    let A := k x u ⊔ k y v
    ∀ᶠ i in r.U.f, ∀ α, ok r D i α →
      (reg D z i α).gain A (A ⊔ k ((1-t)*x+t*y) ((1-t)*u+t*v)) = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
