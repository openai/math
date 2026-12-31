module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spread.GoodTrace
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Period arithmetic tower interface

For a Spread, we use a coarse label field fixing both actions in lattice
coordinates mod ℓ; then larger label fields able to read trace identities
at precision m. The fields are unramified outside a fixed set. Their
degrees are at most exponential in m, their ramification index over p
at least exponential (via cyclotomic padding).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open _root_.NumberField

/-- Label fields. -/
structure Compass (P : Spread) where
  emb : ClosureHom ℚ P.F
  base : GField
  field : ℕ → GField
  bad : Finset Nat.Primes
  base_F : LField.of emb ≤ base.toLField
  le (m) : base ≤ field m
  near {g h : AbsGal P.F} (e : base.proj (emb.galMap g) = base.proj (emb.galMap h)) (s k) :
    Word.mk 1 ((P.sheet s).a g k) = Word.mk 1 ((P.sheet s).a h k)
  D : ℕ
  degree (m) : (field m).d ≤ D ^ (m + 1)
  ram {m} (w : FinPlace (field m)) (hp : w.p.val = P.p) : P.p ^ m ∣ w.ramIdx ℚ
  unram (m) (q) : q ∉ bad → (FinPlace.ratEquiv.symm q).Unram (field m)
  C : ℝ
  C_pos : 0 < C
  trace {m} (w : FinPlace (field m)) (hw : w.p ∉ bad)
      (g : AbsGal P.F) (hg : (field m).proj (emb.galMap g) = w.arFrob ℚ) :
    ∃ t : 𝓞 P.E, (∀ σ : P.E →+* ℂ, ‖σ t‖ ≤ C * (w.p.val : ℝ) ^ P.α) ∧
      ∀ s, Word.mk m ((P.sheet s).A g).trace = (P.sheet s).codec.red m t

/-- Availability given GoodTrace. -/
def CompassAPI : Prop :=
  ∀ P : Spread, P.GoodTrace → Nonempty (Compass P)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
