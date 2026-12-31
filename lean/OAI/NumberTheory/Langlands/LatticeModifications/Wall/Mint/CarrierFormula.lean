module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Consistent
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # Using a specific formula on a carrier -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {A : Type} [Preorder A] {T : Node.Tower R.k A} {C : City S σ T}
    {X : Node R.k} {P : Counter S σ} (w : Window X P)

/-- Expression for x on the reduced carrier, matching polynomial p. -/
def Window.Entry (x : w.view.K) (j : ℕ) (d : P.E) (p : P.desk.Poly) :=
  let m := w.view.fromRestrict (w.view.space.red (P.extent d)).ι
  Node.Match _ ((EPicR.pull m.map).comp P.H) j (m.kPull x) p

lemma Window.Entry.on {w : Window X P} {x j d p} (h : w.Entry x j d p) :
    w.view.MatchOn P.H j (P.extent d) x p :=
  Node.matchOn_of_red h

lemma City.carrier [C.Flourishes] [C.Detects] {i : C.Site} {s x j d p}
    (m : i.Entries s j x) (h : i.w.Entry x j d p) :
    Later i (fun b f =>
      (C.battalion.q b).desk.Formula (f.script s) [f.depth d] (f.poly p)) := by
  have n : i.Entries [(d,p)] j x := by
    rintro _ _ h
    cases List.mem_singleton.mp h
    exact Window.Entry.on ‹_›
  exact (consistent m n).mono fun _ f a _ _ e => a e (List.mem_cons_self)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
