module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelCurrent

/-!
# Normalization rule on slices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel

open AG Space _root_.CategoryTheory Wall

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] {S : Shape R}

def Pocket.water {O : Layer S} [NeZero O.level] {x : S.atlas O.level (baseAlg R.k)}
    {c : Comb x} (p : Pocket O c) : CH p.T :=
  ((R.stream _).thenAs (flatOp p.aim)
    (Subsingleton.elim .. : _ = toPt _)).eval (ptClass _)

/-- The slice operation converts the raw coordinate class into the
stream class even in a relative situation. -/
class RunAPI (S : Shape R) : Prop where
  normalized {O : Layer S} [NeZero O.level]
      {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} (hc : OpenImm c.inc) (ho : c.Oriented)
      {M : Farm O} {f : M.space ⟶ O.space} {m} (hf : LiesOver M f m)
      {p : Pocket O c} {y} (hp : p.Fit y)
      {B : Booth M p} [Good B.U] (h : B.Fit f) {n} (θ : ECy M.space n) :
      h.slice θ ∈ grade B.P (n - S.overhead O.level) ∧
      ∀ [Good p.E] [Good p.T] {V T'} (v : V ⟶ B.U), PQPChart v →
      ∀ (j : T' ⟶ V) (u : T' ⟶ B.P) (s : IsPullback j u v B.cut)
        (β : Op (v ≫ B.chart)),
      ECy.eval (v ≫ B.showM) θ = β.eval (O.rawClass p.layer) →
      etPull u (h.slice θ) = β.act (s.paste_vert h.square) p.water

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
