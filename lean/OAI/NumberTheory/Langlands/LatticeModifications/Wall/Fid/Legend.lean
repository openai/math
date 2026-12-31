module

public import OAI.NumberTheory.Langlands.AG.ECy.Clip
public import OAI.NumberTheory.Langlands.AG.MiniEtale
public import OAI.NumberTheory.Langlands.AG.EulerAt

/-!
# Reading the cycle portions of the Fiducial glossary
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]

open Classical in
/-- Cycle-level meanings at dimension bound n. -/
structure Annotations (X : Space k) (n : ℤ) : Prop where
  chart {U : Space k} {u : U ⟶ X} (hu : PQPChart u) :
    DimLE U n ∧
    (∀ z : ECy X n, ∃! c, c ∈ Cy.graded U n ∧ Cy.classMap U c = ECy.eval u z) ∧
    ∀ x : U.Pt, HasDim x n →
      HasDim (ptMap u x) n ∧ ∃ r : ℚ, 0 < r ∧ ∀ (z : ECy X n) (c), c ∈ Cy.graded U n →
        Cy.classMap U c = ECy.eval u z → c x = r * ECy.coeff (ptMap u x) z
  coefficients (a : X.Pt → ℚ) :
    ∃! z : ECy X n, ∀ x, HasDim x n → ECy.coeff x z = a x
  clip (z : ECy X n) (s : Set X.Pt) (x) (hx : HasDim x n) :
    ECy.coeff x (ECy.clip s z) = if x ∈ s then ECy.coeff x z else 0

/-- Cuts and proper pushforward with closed support,
read on pullbacks of charts on X along Y → X. -/
structure Lines {X Y : Space k} (i : Y ⟶ X) : Prop where
  push (hi : PQPProper i) {U V : Space k} {u : U ⟶ X} {v : V ⟶ Y} {j : V ⟶ U}
    (hu : PQPChart u) (sq : IsPullback v j i u) :
    PQPChart v ∧ BProper j ∧
    ∀ {n} (z : ECy Y n), ECy.eval u (ECy.push i z) = BM.push j (ECy.eval v z)
  closed (hi : ClosedImm i) : PQPProper i
  ext {m} (hi : ClosedImm i) (hd : DimLE Y m) {z z' : ECy Y m}
    (h : ∀ {U V : Space k} {u : U ⟶ X} {v : V ⟶ Y} {j : V ⟶ U},
      PQPChart u → IsPullback v j i u → ECy.eval v z = ECy.eval v z') : z = z'
  cut (hi : ClosedImm i) {U V : Space k} [Good U] {u : U ⟶ X} {v : V ⟶ Y} {j : V ⟶ U}
    (hu : PQPChart u) (sq : IsPullback v j i u)
    {n m} (hd : DimLE Y m) (eq : n = m+1)
    {L : QC X} (hl : L.HasRank 1) (s : L.Sec) (hs : s.zeroSet ⊆ Set.range (ptMap i)) :
    let t := s.pull u
    let D := ptMap u ⁻¹' Set.range (ptMap i)
    ((QC.pull u).obj L).HasRank 1 ∧ t.zeroSet ⊆ D ∧ Good t.zeros.space ∧
    Good (locus D) ∧ Mono (locus.incl D) ∧
    ∃ f : V ⟶ locus D, ∃ g : t.zeros.space ⟶ locus D,
      f ≫ locus.incl D = j ∧ g ≫ locus.incl D = t.zeros.ι ∧
      BProper f ∧ BProper g ∧ Function.Bijective (BM.push f) ∧
      ∀ z : ECy X n, BM.push f (ECy.eval v (ECy.cap (eulerAt s i) m z)) =
        BM.push g ((euler t).eval (ECy.eval u z))

variable (k)

/-- Cycle facts for the measurement glossary. -/
structure Legend : Prop where
  unit (X : Space k) : (QC.unit X).IsLine
  good {X : Space k} : PerfectQP X → Good X
  flat {X U V : Space k} [Good U] {u : U ⟶ X} {v : V ⟶ X}
    (hu : PQPChart u) (hv : PQPChart v) (a : V ⟶ U) (e : a ≫ u = v) :
    BFlat a 0 ∧ etPull a = (flatOp a).eval ∧
      ∀ {n} (z : ECy X n), etPull a (ECy.eval u z) = ECy.eval v z
  ext {X : Space k} {n} {z z' : ECy X n}
    (h : ∀ {U : Space k} {u : U ⟶ X}, PQPChart u → ECy.eval u z = ECy.eval u z') : z = z'
  pull {X Y U : Space k} {u : U ⟶ Y} {f : Y ⟶ X} (hf : MiniEtale f) (hu : PQPChart u)
    {n} (z : ECy X n) : ECy.eval u (ECy.pull f z) = ECy.eval (u ≫ f) z
  top {X : Space k} {n} : Charted X → DimLE X n → Annotations X n
  lines {X Y : Space k} (i : Y ⟶ X) : Charted X → Charted Y → Lines i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
