module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.Gr.FreeRep
public import OAI.NumberTheory.Langlands.AG.ProjB.Cell
public import OAI.NumberTheory.Langlands.AG.Duality
public import OAI.NumberTheory.Langlands.LatticeModifications.AtStd
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesPair
public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation

/-!
# Evaluation on linear approximations

Edidin--Graham comparison target. We evaluate on Jouanolou-enhanced
approximations. Indeed on the affine perfected bases that occur there, we
can lift jet torsors to honest lattices. The evaluation statement works for
any such lift. `Reading` asserts evaluation bijective in a specified range.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type)

/-- A linear approximation with smooth base; affine Jouanolou device. -/
structure View where
  l : ℕ
  pos : 0 < (l : ℕ∞)
  r : Gr.FreeRep (jet p k n E l)
  d : ℕ
  smooth : Smooth (toPt r.B)
  pure : PureDim r.B d
  J : Space k
  qp : QP J
  affine : IsAffine J
  h : J ⟶ r.B
  j : ℕ
  cell : ProjB.Cell h j

namespace View

variable {p k n E} (D : View p k n E)

abbrev S : Space k := D.J.perfection p

def m : ℤ := D.d + D.j

variable [Finite E]

/-- A lattice lifts the torsor: each frame of the torsor gives
a jet isomorphism with the standard lattice, equivariantly. -/
def Lifts (t : D.S ⟶ latSpace p k n E) : Prop :=
  ∃ a : pb (D.r.π.perfection p) (D.h.perfection p) ⟶ isoJet p k n E D.l,
    a ≫ isoJet.src .. = pb.snd .. ≫ t ∧
    a ≫ isoJet.tgt .. = toPt _ ≫ latSpace.stdHom .. ∧
    ∀ ⦃A⦄ (g : jetPerf p k n E D.l A)
      (x y : pb (D.r.π.perfection p) (D.h.perfection p) A),
      y.val.2 = x.val.2 → y.val.1 = (D.r.a.perfection p).act g x.val.1 →
      ∃ e, a.app y = isoJet.follow (a.app x) ((jetPerf.arrow _ _ _ _ D.pos).app g) e

variable [BM (Space k)] [Biv (Space k)]

/-- Evaluation on the oriented base gives the actual Chow homology classes
of the mixed space, in grades i with i+b<N. -/
def Reading (N : ℤ) (t : D.S ⟶ latSpace p k n E)
    {Y : Space k} (f : Y ⟶ latSpace p k n E) (b : ℤ) : Prop :=
  Good (pb f t) ∧ ∀ [Good D.S] {x : CH D.S}, Duality x D.m →
    ∀ i, i + b < N →
      Set.BijOn (fun α : Op f => α.act (pb.isPullback f t) x)
        {α | α.HasDegree i} (grade (pb f t) (D.m - i))

end View


variable [Finite E] [BM (Space k)] [Biv (Space k)]

/-- Evaluation bridge (torus = rank-one lattice instance). -/
structure ViewTheorem : Prop where
  rich (l : ℕ) (hl : 0 < l) (N : ℤ) :
    ∃ D : View p k n E, D.l = l ∧ D.r.High N
  lift (D : View p k n E) : ∃ t, D.Lifts t
  duality (D : View p k n E) :
    ∃ (_ : Good D.S) (x : CH D.S), Duality x D.m

  read (D : View p k n E) {N : ℤ} (hi : D.r.High N) {t} (h : D.Lifts t) :
    D.Reading N t (𝟙 _) 0 ∧
    (∀ u, D.Reading N t (chain.src p k u) (wordDim u)) ∧
    ∀ u v, D.Reading N t (pair.fst p k u v ≫ chain.src ..) (wordDim u + (wordDim v : ℤ))

  split (D : View p k 1 (E × Fin n)) {N : ℤ} (hi : D.r.High N) {t} (h : D.Lifts t) :
    (∀ u, D.Reading N t (pb.snd (chain.src p k u) (Fix.input p k n E)) (wordDim u)) ∧
    ∀ u v, D.Reading N t (pb.snd (pair.fst p k u v ≫ chain.src ..) (Fix.input p k n E))
      (wordDim u + (wordDim v : ℤ))

end OAI.NumberTheory.Langlands.LatticeModifications
