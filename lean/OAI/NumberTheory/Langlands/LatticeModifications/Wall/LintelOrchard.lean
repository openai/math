module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Screen-bill formula over an orchard

Orchard means a finite family of badge points with disjoint small
orbit closures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory MeasureTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}

def Badge.canopy (b : Badge S (baseAlg R.k)) (l : ℕ) : Set (S.atlas l).Pt :=
  (S.gd l).hull {bpt ((ptIso _).hom ≫ ofPoint (b.low l))}

def Badge.twigs (b : Badge S (baseAlg R.k)) (l : ℕ) :
    Set (S.atlas l (baseAlg R.k)) :=
  { y | bpt ((ptIso _).hom ≫ ofPoint y) ∈ b.canopy l }

def Reading.lands (r : Reading D O) (b : Badge S (baseAlg R.k))
    (d : D.Stone) : O.sp (baseAlg R.k) :=
  letI : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  r.pick b.inspector d

structure Orchard {I : Type} (b : I → Badge S (baseAlg R.k)) (l : ℕ) : Prop where
  apart : Pairwise (fun i j => Disjoint ((b i).canopy l) ((b j).canopy l))
  irred (i : I) : IsIrreducible ((b i).canopy l)
  dim (i : I) : DimLE ((S.atlas l).red ((b i).canopy l)).space (S.overhead l)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)] [NeZero O.level]

def Layer.wingBill (O : Layer S) [NeZero O.level] {X U : Space R.k}
    (f : X ⟶ O.sp) (u : U ⟶ X) (x : U (baseAlg R.k))
    (z : ECy X (S.overhead O.level)) : ℚ :=
  let g := u ≫ f ≫ O.spBase
  localDegree (g ≫ Shape.wing (g.app x)) ((ptIso _).hom ≫ ofPoint x)
    (ECy.eval u z) ((R.meadowOp _).eval (ptClass _))

/-- Mass on the full special preimage of any orchard is the
trace-average, summed over sites, of local wing moments at label picks. -/
structure OrchardLaw (r : Reading D O) (ν : LocallyConstant D.Stone ℝ →ₗ[ℝ] ℝ)
    (μ : Cup.Degree O.spAct.gd (S.overhead O.level)) : Prop where
  valid : μ.Valid
  formula {I : Type} [Fintype I] {b : I → Badge S (baseAlg R.k)} (hb : Orchard b O.level)
    {X : Space R.k} {f : X ⟶ O.sp} (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    (e : Set.range (ptMap f) = ptMap O.spBase ⁻¹' (⋃ i, (b i).canopy O.level)) :
    ∃ g : I → (ECy X (S.overhead O.level) →ₗ[ℚ] LocallyConstant D.Stone ℝ), ∀ z,
      μ.mass f z = ∑ i, ν (g i z) / R.Haar.real (b i).stabilizer ∧
      (∀ i d j, j ∈ (b i).stabilizer → g i z (MulOpposite.op j • d) = g i z d) ∧
      ∀ i d {U : Space R.k} (u : U ⟶ X), PQPChart u → ∀ x : U (baseAlg R.k),
        f.app (u.app x) = r.lands (b i) d → g i z d = O.wingBill f u x z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
