module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Rein
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Bolster
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona

/-!
# Repricing by perturbation of velocity
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Mandate Cuisine Supply PIT Sleeve
open Filter _root_.Topology

/-- Keep the rerun books fixed. Perturb the velocity; the resulting rational
booster previews, plus standing hypotheses at the Cab, are enough to recover
a preview at the given velocity. -/
class RepriceKit : Prop where
  squeeze [Serre.Available.{0}]
    {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
    {H : Head P} {q : Policy H}
    {I : Type} {M : Machine I} {r : Cab M P} {c : Quest.CurtainFor r}
    {J : UFrame ℕ} {k : Primetime.Booth r.bare}
    (pos : 0 < q.j) {g : ℝ} (clear : P.Clear g) (room : g * q.j ≤ q.τ)
    (cab : P.Good ∧ ∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational → Quest.Rich (r.drive w) c)
    (e : ℕ → Book H)
    (bolster : ∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational → P.s.w ≤ w →
      ∃ L, ((q.drive w L).boost (fun i => (e i).drive w)).Bolster J
        ((q.drive w L).slate (r.drive w) k) (Quest.recipe (r.drive w) c q.j)) :
    Preview ((q.slate r k).plan (Quest.recipe r c q.j)) J

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
