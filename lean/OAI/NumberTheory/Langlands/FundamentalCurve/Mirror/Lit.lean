module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Illustrated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Cylinder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Sampler

/-! Marker criterion at the end of play. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle ED Code Torsion Filter Topology
open Matrix
open scoped Ac Space
set_option autoImplicit false
open Var
open scoped Classical

/-! Glass/camera pairs on words. -/

def Lane.fst (w v : Tree) (p : Lane w) : Lane (w.pair v) := (.inl p.1,p.2)
def Lane.snd (w v : Tree) (p : Lane v) : Lane (w.pair v) := (.inr p.1,p.2)

abbrev Scene (Λ : Type) (w : Tree) {C : Ac.{0}} [Abel C] :=
  Glass (Lane w) (w.pos → Λ) (C:=C)

/-- How cameras fit across words. -/
structure Scene.Pair {C : Ac.{0}} [Abel C] [Tensor C] {Λ : Type} {w v : Tree} {X Y : C}
    (a : Scene Λ w X) (b : Scene Λ v Y) (c : Scene Λ (w.pair v) (X ⊗ₒ Y)) : Prop where
  slide (l x y) : c.slide l x y =
    a.slide (l ∘ Sum.inl) (x ∘ Lane.fst w v) (y ∘ Lane.fst w v) ⊗ₐ
    b.slide (l ∘ Sum.inr) (x ∘ Lane.snd w v) (y ∘ Lane.snd w v)
  product (p) :
    (a.R (p ∘ Lane.fst w v)).Product (b.R (p ∘ Lane.snd w v)) (c.R p)

variable [Phases] [Division] [TorsionData]


section

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured C] [TensorMeasured C] [Space N] [Space C] [LengthComplete C]
    {S : Stage M N C} {Λ I : Type}

/-- Budgeted single stage, through a passive portfolio of markers. -/
structure Glass.Port (n : Type) [Fintype n] {X : C}
    (c : Glass n Λ X) (s : Sheet S X) : Prop where
  parked :
    ∃ f : Folio N n X,
      f.Valid (Print.Ideal s) ∧
      ∀ {J : Type} [Fintype J] (q : Hull.Query n J), q.Good 0 →
        f.scanner J q = ((c.R q.p).tape q.degree q.u).sample (Col.copies J X) q.pt
  sample {J : Type} [Fintype J] (q : Hull.Query n J) : q.Good 0 →
    Print.Ideal s (Col.num J)
      (((c.R q.p).tape q.degree q.u).sample (Col.copies J X) q.pt)
  scalar (a) : Print.Ideal s (.plus .one .one) (Space.scalar X a).graph
  slide (l a b) : Print.Ideal s (.plus .one .one) (c.slide l a b).graph

variable {X : I → C}

/-- Marker criterion. -/
def Lit (U : UFrame I) (r : Negative S X Λ) (τ : BaseToll Λ) :=
  ∀ (Y : I → C) (g : ∀ i, Grading (X i) (Y i) (Fin (r.tray i).n)),
    (∀ i k, ((g i).cut k).ker = (r.tray i).F.lo k) →
    (∀ i k, ((g i).cut k).dom = (r.tray i).F.hi k) →

    ∃ c : ∀ (w : Tree) (i), Scene Λ w (w.eval (X i)),
      (∀ w, Focus U (wordToll τ w) (fun i => w.grade (g i)) (fun i => r.key i w) (c w)) ∧
      (∀ w i, Glass.Port _ (c w i) ((r.tray i).s.word w)) ∧
      ∀ w v i, Scene.Pair (c w i) (c v i) (c (w.pair v) i)

end

class LightingLaw : Prop where
  marks {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured C] [TensorMeasured C] [Space N] [Space C] [LengthComplete C]
    {S : Stage M N C} {Λ I : Type} [Fintype Λ]
    {U : UFrame I} {X : I → C} {r : Negative S X Λ} {τ : BaseToll Λ} :
    IsCloud U r τ → Lit U r τ → Marks U r τ

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
