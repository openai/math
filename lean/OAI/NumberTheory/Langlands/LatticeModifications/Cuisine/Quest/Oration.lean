module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Radiance

/-!
# Reading zero-yaw lighthouse receipts as earned charges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Cube PIT Supply LongBridge Mandate Rees Peak Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}
  [Serre.Available.{0}]

variable {ρ : Roster} {T : Wall.Shape ρ} {x z : Pod T M}
    (r : Cab M P)
    {Ω : Worth.Mask S} {e : Eagle P.s Ω}
    (i : Lighthouse.Sail e x) (k : Lighthouse.Sail e z)

lemma booth_eq (a : Bracket x z) (al : a.left.yaw = 0) (ar : a.right.yaw = 0) :
    (Lighthouse.booth (r.floor e) i k).chest a =
      chest r Ω (Lighthouse.width a) a.box := by
  rw [Lighthouse.booth_left _ _ _ ar, al, Lighthouse.Sail.fee_zero]
  rfl

variable {r i k}

lemma Merit.oration {j : ℚ} {B B₀ : Book r} {c : CurtainFor r}
    (h : Merit r c j B B₀)
    (pos : 0 < Worth.mass Ω Ω) (v : e.Valid) (rent : e.rent = P.rent)
    {g : ℚ} {a : Bracket x z}
    (row : Lighthouse.FundedRow (r.floor e) P.feather.paint i k g a j)
    (al : a.left.yaw = 0) (ar : a.right.yaw = 0)
    {ys mark d} (swell : Swell M (station r) (Lighthouse.width a) a.box ys mark d) :
    Earned h.fair.toGlass Ω j ((Lighthouse.booth (r.floor e) i k).chest a)
      (B.k (Lighthouse.width a) a.box)
      (fun m => d * fee P j (Lighthouse.width a) m) :=
  h.earns pos ((snow_iff_broad v rent).mpr row.broad) swell (booth_eq r i k _ al ar)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
