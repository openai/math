module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowRestrict

/-! # The column test in wires -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

open scoped Ac
open Filter Topology

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable (W : Wires A k)

variable {X Y Z : W.C} {ι : Type} [Fintype ι]

def Covers (g : ι → Mor Y Y) : Prop :=
  ∃ (Z : W.C) (a : ι → Mor (Y ⊗ₒ Z) (Y ⊗ₒ Z)),
    0 < W.size Z ∧ (∑ i, g i ▷ₐ Z ≫ₐ a i) = aid _

def Joint (g : ι → Mor Y Y) : Prop :=
  ∃ (Z : W.C) (f : Mor Z Y), W.score.Clear f ∧ f ≠ 0 ∧ ∀ i, f ≫ₐ g i = 0

def Eqn (x : Mor X X) (g : ι → Mor Y Y)
    (a : ι → Mor (Y ⊗ₒ X) (Y ⊗ₒ X)) : Prop :=
  Y ◁ₐ x = ∑ i, g i ▷ₐ X ≫ₐ a i

def At (x : Mor X X) (g : ι → Mor Y Y)
    (a : ι → Mor (Y ⊗ₒ X) (Y ⊗ₒ X)) (p : G.Pt) : Prop :=
  W.score.StrictAt (A.inc p) x ∧
    (∀ i, W.score.StrictAt (A.inc p) (g i)) ∧
    (∀ i, W.score.StrictAt (A.inc p) (a i))

structure Fathom : Prop where
  uncover {ι : Type} [Fintype ι] {Y : W.C} (g : ι → Mor Y Y) :
    (∀ i, W.score.Clear (g i)) → Covers W g ∨ Joint W g
  detect {ι : Type} [Fintype ι] {X Y Z : W.C}
    {x : Mor X X} {g : ι → Mor Y Y}
    {a : ι → Mor (Y ⊗ₒ X) (Y ⊗ₒ X)} {f : Mor Z Y} {p : G.Pt} {t : ℝ} :
    0 < t → 0 < W.size X →
    Eqn W x g a → At W x g a p → W.score.StrictAt (A.inc p) f →
    2 * ∑ i, W.score.q (A.inc p) (2*t) (f ≫ₐ g i) < W.score.q (A.inc p) t f →
      (t : EReal) ≤ W.score.depth (A.inc p) x

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

