module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Covenant

/-! # Teller till on tester representations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open _root_.CategoryTheory Limits DG Test Collapse Lab
open scoped NNRat

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)
    (T : Test Q.ι) (m : Q.E → T.Push)

namespace Covenant

variable {C : DGCat.{0}} [Stable C] (P : Price C.triCat) (a : T.Feasible C)

/-- Till from the tester, naming it given only feasibility of coefficients. -/
@[instance_reducible] def cash : Till Q.dir where
  home := {
    C := T.Rep C
    P := ⟨(T.venue P a).P.price, (T.venue P a).P.χ⟩
  }
  mark d := (m d).mark C

end Covenant

namespace Handshake

open Covenant

variable {C : DGCat.{0}} [Stable C] (P : Price C.triCat) (a : T.Feasible C)

variable {Q T m} {n : ℕ} (h : Q.Handshake T m n)

def rejudge {ι : Type} {D : DGCat.{0}} [Stable D] {L : Lab ι}
    (b : L.Chart D.triCat) (L' : Lab ι) : L'.Chart D.triCat := ⟨b.price,b.χ⟩

include h

lemma cast (f : (L : Lab Q.ι) → L.Chart (T.Rep C).triCat → Prop) :
    f T.cone (T.venue P a).P → f Q.dir.cone (cash Q T m P a).home.P := by
  change _ → f Q.cone (rejudge (T.venue P a).P Q.cone)
  rw [← h.cone]
  exact id

variable [TariffLaw] {P} (p : P.Complete)

include p

lemma bench :
    (cash Q T m P a).home.P.Bench n :=
  h.cast P a (fun _ b => b.Bench n) (h.rich.priced p).bench

lemma complete :
    ∀ z ∈ Q.dir.cone.tube, ((cash Q T m P a).home.P.price z).Complete :=
  h.cast P a (fun L b => ∀ z ∈ L.tube, (b.price z).Complete)
    (fun _ => (h.rich.priced p).complete)

end Handshake

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
