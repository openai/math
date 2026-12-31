module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-!
# Pull nominality via a passport over the identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open CategoryTheory

variable {ι ν : Type} [Finite ι] {L : Lab ι}
variable {A B : L.Venue} {r : ℝ} {F : A.C ⟶ B.C}
variable {d e : ℕ} {p : (ι → ℝ) →ₗ[ℝ] (ν → ℝ)}

lemma Venue.Passport.carry_nominal (h : A.Passport B (.id _) r F)
    (a : A.P.Bench d) (b : B.P.Bench e) (hb : B.P.Nominal p) :
    A.P.Nominal p := by
  intro x hx
  refine Chart.Quiet.pull ?_ a b h.safe (fun _ hz => h.open_quotes hz)
  exact hb hx

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
