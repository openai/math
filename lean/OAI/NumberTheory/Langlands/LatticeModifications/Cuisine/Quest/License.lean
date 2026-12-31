module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Drive

/-!
# Peak aperture earnings as binary velocity varies

The cab is on a good site and there are rational Rich supplies on a
neighborhood. The entire curtain remains fixed. The theorem on earning is
as for a single rational speed; in addition, effective recipes on the
same bare meals are ordered as speed increases.

Part of the passage to real speeds: formulated using site Good so also
tested at more restricted speeds when that predicate includes rationality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Filter _root_.Topology Mandate PIT LongBridge Supply

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}
variable [Serre.Available.{0}]

def GoodCab (r : Cab M P) (c : CurtainFor r) : Prop :=
  P.Good ∧ ∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational → Rich (r.drive w) c

theorem GoodCab.drive {r : Cab M P} {c : CurtainFor r} (h : GoodCab r c) :
    ∀ᶠ w in 𝓝 P.s.w, (P.drive w).Good → GoodCab (r.drive w) c :=
  h.2.eventually_nhds.mono fun _ t g => ⟨g, t⟩

end

class License [Serre.Available.{0}] : Prop where
  shines
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r} :
    GoodCab r c → ∀ j, Shines r c j
  mono
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r} {w} :
    GoodCab r c → GoodCab (r.drive w) c → P.s.w ≤ w →
    ∀ {j x a ys m k}, Snow P j x → Snow (P.drive w) j x →
      Swell M (station r) x a ys m k → ∀ Ω,
      (recipe r c j).k x a Ω ≤ (recipe (r.drive w) c j).k x a Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
