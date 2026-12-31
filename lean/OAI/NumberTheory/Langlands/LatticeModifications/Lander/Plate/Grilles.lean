module

public import OAI.NumberTheory.Langlands.LatticeModifications.Grille

/-!
# Widened homes land in grilles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission Rush Lander
open ArithmeticShtukas Mountain

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {C : Costumer K} {S : Script}

open _root_.CategoryTheory

/-- Narrow homes widen onto screens in a qualified place. -/
def Lander.Plate.Grilles (P : Plate l C S) : Prop :=
  ∀ (A : P.wideFilm.reel.Layout)
    ⦃y w W n c F⦄ ⦃t : Terrain l y⦄,
    let q := P.dressed A
    1 ≤ w → w ≤ W →
    (q.reel.pair (fun _ => w) (fun _ => W)).Both frame
      (q.dials.buttons (fun _ => w)) n c (q.film.pad F t).data →
    ∀ ⦃b : Beam c⦄ ⦃s⦄, b.Positive →
      ∀ x ∈ q.film.home F t w b s, ∀ x', ((q.lift .direct c F t w W).obj x ≅ x') →
        x' ∈ P.grille A F t W b s

end OAI.NumberTheory.Langlands.LatticeModifications
