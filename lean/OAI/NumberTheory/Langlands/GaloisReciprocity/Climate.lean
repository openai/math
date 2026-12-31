module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.GaussianDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EN.Physical

/-!
# Climate: passive thermal experiments displayed in the static rack

Interface shared by chamber methods in P8. Anchors at physical rate 1;
normalization per wire later, according to users' scale conventions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN

structure Climate (S : Static) where
  G : EN.Geo finiteKit
  embed {A : Alphabet} : State G A → S.Flag A

namespace Climate

variable {S : Static} (C : Climate S)

structure Valid : Prop where
  cone : IsCone C.G
  controlled : Control C.G
  hasSplit : EN.Split C.G
  hasRate : HasRate C.G 1
  embed_zero (A : Alphabet) : C.embed (0 : State C.G A) = 0
  dist_embed {A : Alphabet} (x y : State C.G A) : dist (C.embed x) (C.embed y) = dist x y
  embed_push {A B : Alphabet} (g : A.Gate B) (x : State C.G A) :
    C.embed (push g x) = S.run g.port (C.embed x)
  embed_tens {A B : Alphabet} (x : State C.G A) (y : State C.G B) :
    C.embed (x ⊗ₑ y) = S.run (.left A B) (C.embed x) + S.run (.right A B) (C.embed y)
  gaussianPair {A : Alphabet} (x y : State C.G A) :
    GaussianPair ((C.embed x).pairLaw (C.embed y))
      ((C.embed x).pair (C.embed x)) ((C.embed y).pair (C.embed y))
      ((C.embed x).pair (C.embed y))

variable {A B : Alphabet}

/-- Displayed thermal line on the whole alphabet. -/
def thermal (A : Alphabet) (t : ℝ) : S.Flag A := C.embed (anchor C.G A t)

/-- Thermal line of a port. For t>0, depends only on the partition into
fibers of `get`; for t<0, depends only on the partition into orbits of `put`. -/
def tag (p : Port A B) (t : ℝ) : S.Flag B :=
  S.run p (C.thermal A t)

@[simp] theorem tag_refl (t : ℝ) : C.tag (.refl A) t = C.thermal A t := S.run_refl _

theorem tag_trans {D : Alphabet} (p : Port A B) (q : Port B D) (t : ℝ) :
    C.tag (p.trans q) t = S.run q (C.tag p t) := S.run_trans ..

end Climate

end OAI.NumberTheory.Langlands.GaloisReciprocity
