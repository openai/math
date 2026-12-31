module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spot
public import OAI.NumberTheory.Langlands.LatticeModifications.Province
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-!
# Fee endorsement at a Fleck

The implication runs from the *fee* to box membership. For a fee
whose predicted revenue is the geometric rent, this allows Era fiscal
policy to witness payment of the point lease through shallow boxes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {j : ℕ} {v : I → Venue l y}

/-- If a site claims a positive fee, then for any lower positive threshold
we can remark that site (without archimedean displacement) into the point
box at the respective depth. -/
def Fleck.Soaked (f : Fleck v j) (U : UFrame I) (P : Province l) (e : P.O.Fee) : Prop :=
  ∀ᶠ i in U.f, ∀ (x : ((v i).quake j).Pair) (s : ℝ), 0 < s → s < e (P.site _ x) →
    ∃ w : l.Window, w.1 = 1 ∧ x.window w ∈ f.zone i s

lemma Fleck.Soaked.reindex {f : Fleck v j} {U P e}
    (h : f.Soaked U P e) {V : UFrame J} {a : J → I}
    (t : Tendsto a V.f U.f) :
    (f.reindex a).Soaked V P e :=
  t.eventually h

end OAI.NumberTheory.Langlands.LatticeModifications
