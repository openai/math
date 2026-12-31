module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Receipt

/-!
# Mixed unary width and schedule check (Paper 5)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Filter

/-- Billing with possibly varying arity. -/
def bill (S : Scheme) (d : Draft) (A : Tokens) : ℚ :=
  weight (S.base d A) - ∑ g ∈ S.dust d A, weight g / (S.arity g).val

def NoStep (t : Token) : Prop := ∀ k, t.kind ≠ .step k

/-- Profile, even in the absence of a budget constraint. -/
structure Film (S : Scheme) (d : Draft) (m : ℕ) (T : Tray) (ε : ℚ) : Prop
    extends Scan S d m T where
  size : ∀ t ∈ T.kit.tokens, t.addr.n = d.n
  chips : ∀ t ∈ T.kit.tokens, ∀ x ∈ ink S d t, x.col = S.col ∧ x.q < ε
  fresh : ∀ t ∈ T.kit.tokens, ∀ u ∈ T.kit.tokens, t ≠ u → Disjoint (ink S d t) (ink S d u)
  mark : ∀ t ∈ T.kit.tokens, ∀ k l, t.kind = .mark k l →
    S.base d {t} = {S.tag d t} ∧ S.dust d {t} = ∅
  drift : ∀ A ⊆ T.kit.tokens,
    A.width S.col ≤ bill S d A ∧ bill S d A < A.width S.col + ε ∧
    ∀ c, c ≠ S.col → A.width c = 0
  powder : ∀ A ⊆ T.kit.tokens, (∀ t ∈ A, NoStep t) → variance S d A < ε

structure Wash {I : Type} {U : UFrame I} (S : Scheme) (D : Deck U) (s : Tempo U) : Prop where
  grow : Tendsto (fun i => (s.design.seq i).n) U.f atTop
  design : s.regime.lo.Frozen s.design.seq
  timing : ∀ A, (∀ᶠ i in U.f, A i ⊆ (D.kit i).tokens) → s.regime.lo.Frozen A
  zoom : ∀ᶠ i in U.f, Tendsto s.regime.seq (s.regime.lo.inn i).f atTop
  film : ∀ ε > 0, ∀ᶠ i in U.f, Film S (s.design.seq i) (s.regime.seq i) (D.tray i) ε

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
