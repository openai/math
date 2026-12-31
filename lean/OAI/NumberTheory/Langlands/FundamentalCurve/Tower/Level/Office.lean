module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK.Top
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Note
public import OAI.NumberTheory.Langlands.RenewalNarrow

/-!
# Box office
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [SecondCountableTopology T.K] [Division]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Filter
@[expose] public section

structure Studio (L : T.Level) (l : t.Label q.G) : Prop where
  le : lie q ≤ L
  setup : l.RunSetup (T.motion q)

namespace Studio

variable (s : L.Studio l)

structure Wager (f g : Profile q.G) (S : Set L.Z) (F U : Pattern (TimeGroup q.G)) : Prop where
  slot : l.Badge f
  cap : l.Badge g
  pos : 0 < f.mass
  erodes : Contact.Erodes f F.toProfile g
  caps : Contact.Caps f g U.toProfile
  upper : U.IsProfile
  sep : ∀ z, z ∉ S → f.right (TimeGroup.map (projOfLE s.le) z) ⊓ g = 0

def Pass (f g : Profile q.G) (p : Nat.Primes) (ε : ℝ) : Prop :=
  ∀ {S F U}, s.Wager f g S F U → ∀ {d} [Fintype d] {c : L.Casing l d} (h : c.OK),
    (∃ V, Width.Positive V ∧ 0 < c.F.shift V) →
    (c.libretto (f.mass + g.mass) f g).Runs (c.F.domain f.mass) S
      (F.pull (projOfLE s.le)) (U.pull (projOfLE s.le)) (h.price f g)
      (L.note p g.mass) (L.note p ε) ε

structure Office : Prop where
  fit {d} [Fintype d] (F : Parade B.P r q.G d) : F.Valid l (T.motion q) B.heightScalar →
    ∃ c : L.Casing l d, c.OK ∧ c.F = F
  pass {u} : l.Tip u 1 → ∀ (g : Profile q.G), ∀ p ∈ t.uses, ∀ ε > 0,
    ∀ᶠ n in atTop, s.Pass (u n) g p ε

end Studio

class BoxOffice (L : T.Level) : Prop where
  opens {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (s : L.Studio l) : s.Office

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
