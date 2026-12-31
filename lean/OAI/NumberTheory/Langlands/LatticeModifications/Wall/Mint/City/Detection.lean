module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Dull
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # Interface for detecting the value of an exponential match -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City S σ T} [C.Flourishes] {i j : C.Site}

variable (C) in
class Detects : Prop where
  detect {i : C.Site} {z : i.Q.Pixel} {n P}
    (h : (i.spot z).Match (i.Q.value z) n 0 P) : Fades i z.set P

variable [C.Detects]

lemma Site.detect {z : i.Q.Pixel} {x P n}
    (h : (i.spot z).Dull n x)
    (e : (i.spot z).Match (i.Q.value z) n x P) :
    Fades i z.set P := Detects.detect (h.cut e)


omit [C.Flourishes] [C.Detects] in
lemma Site.entry {s x n} (h : i.w.Matches s n x)
    {d P} (m : (d,P) ∈ s) {z : i.Q.Pixel} (hz : z.set ⊆ i.Q.extent d) :
    (i.spot z).Match (i.Q.value z) n ((i.far z).kPull x) P := by
  rw [Site.far,Node.Map.kPull_trans]
  exact h m (i.near z) z.reduced (fun p => hz (z.mem p))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
