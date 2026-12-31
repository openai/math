module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Shoot
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rated
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.GField

/-!
# License API: arithmetic setup

For measured v the Port can be identified with one over Cp, rated.
Any source observable witnessed for freshness at some place can be
lifted as o, and earns a padded seed o+x. The lifted o has the Slot
at star (via specialization), not necessarily other ports; there
we will use new slot hypotheses as available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread

structure Station (P : GField) (v : FinPlace P) (R : Type) [CommRing R] where
  T : Thermal (Cp v.p)
  M : Model T
  cast : T.Tag → R →+* Cp v.p
  rated : T.Rated

variable {P : GField} {R : Type} [CommRing R]

def Station.port {v} (S : Station P v R) : Port R where
  K := Cp v.p
  T := S.T
  M := S.M
  cast := S.cast

structure License (P : GField) (s : Finset (FinPlace P))
    (emb : ∀ v : FinPlace P, P →+* Cp v.p) where
  R : Type
  [ring : CommRing R]
  O : Office R (FinPlace P)
  wt : O.wt = fun v => v.toPlace.weight
  here (v) (hv : v ∈ s) : Station P v R
  eq (v) (hv : v ∈ s) : O v = (here v hv).port
  pad (A : Lab finiteKit) (y : A → P) (L : ℝ)
    (hL : 0 ≤ L) (int : ∀ i, IsIntegral ℤ (y i))
    (house : ∀ (σ : P →+* ℂ) i, ‖σ (y i)‖ ≤ Real.exp L)
    (q : ℕ) (v₀ : FinPlace P) (hv : ResSlot q (fun i => emb v₀ (y i))) :
    ∃ o : A → R, ∃ B : Lab finiteKit, ∃ x : B → R,
      (∀ v (hv : v ∈ s) t i, (here v hv).cast t (o i) = emb v (y i)) ∧
      O.star.T.Slot q (O.star.tint o) ∧
      (∀ j i w l, ((O j).T.τ i w).abs ((O j).tint x ((O j).T.tag i w) l) ≤ 1) ∧
      Shoot O (A.prod B) (fun p => o p.1 + x p.2) (L+2)

attribute [instance] License.ring

class LicenseAPI : Prop where
  license (P : GField) (s : Finset (FinPlace P))
    (emb : ∀ v : FinPlace P, P →+* Cp v.p)
    (hemb : ∀ v x, ‖emb v x‖ = v.toPlace.abv x) :
    Nonempty (License P s emb)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
