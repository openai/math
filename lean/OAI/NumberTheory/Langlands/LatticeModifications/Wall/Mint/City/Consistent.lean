module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.FadesBlend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # Comparing on K itself -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
  {T : Node.Tower R.k A} {C : City S σ T} {i : C.Site}

/-- Criterion on script entries against special-fiber K class. -/
def Site.Entries (i : C.Site) (s : i.Q.desk.Script) (j : ℕ) (x : i.view.K) :=
  ∀ ⦃d P⦄, (d,P) ∈ s → i.view.MatchOn i.Q.H j (i.Q.extent d) x P

lemma consistent [C.Flourishes] [C.Detects] {s t j x}
    (m : i.Entries s j x) (n : i.Entries t j x) :
    Later i (fun k f => (C.battalion.q k).desk.Agree (f.script s) (f.script t)) := by
  apply later_agree
  intro d e _ _ hs ht
  let z := i.healthy.pixel d ⊓ i.healthy.pixel e
  refine Detects.detect (z:=z) (n:=j) ?_
  rw [← sub_self ((i.near z).kPull x)]
  exact Node.Match.sub (m hs (i.near z) z.reduced (fun p => (z.mem p).1))
    (n ht (i.near z) z.reduced (fun p => (z.mem p).2))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
