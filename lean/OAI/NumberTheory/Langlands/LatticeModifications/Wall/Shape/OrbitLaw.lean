module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.Topology.Langlands.CompactOpen
public import OAI.NumberTheory.Langlands.VClosed.VClosed

/-!
# Orbit dimension and alignment interface

Targets for the geometry of the residual raw atlas. These are calibration
*inputs* to the cup; they do not depend on the cup.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Topology.Langlands

variable {R : Roster} (S : Shape R)

section Fog

variable (l : ℕ∞)

/-- Stable closed hull of badge points. -/
def fog : Set (S.atlas l).Pt :=
  (S.gd l).hull {x | ∃ (A : R.Alg) (b : Badge S A) (P : PrimeSpectrum A),
    point (b.low l) P = x}

lemma isClosed_fog : IsClosed (S.fog l) := (S.gd l).isClosed_hull _

lemma stable_fog : (S.gd l).Stable (S.fog l) := (S.gd l).stable_hull _

lemma mem_fog {A : R.Alg} (b : Badge S A) (P : PrimeSpectrum A) :
    point (b.low l) P ∈ S.fog l :=
  (S.gd l).subset_hull ⟨A,b,P,rfl⟩

/-- Membership in fog suffices for existence of a bounded badge
over a closed valuation ring. -/
def Clear (a : ℤ) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p], VClosed A →
    ∀ y : S.atlas ⊤ A,
      (∀ P, point ((S.forget (m := l) le_top).app y) P ∈ S.fog l) →
      ∃ b : Badge S A, b.data = y ∧ ∀ i, (b.g i).Bounded a

end Fog

class OrbitLaw : Prop where
  /-- Lower bound on dimension of a nonempty orbit closure (stated
  for arbitrary stable closed substages of at most that dimension). -/
  lower {l : ℕ} [NeZero l]
    {X : Space R.k} (c : Charted X) (d : DimLE X (S.overhead l)) (ne : Nonempty X.Pt)
    {f : X ⟶ S.atlas l} (hf : ClosedImm f)
    (s : (S.gd l).Stable (Set.range (ptMap f))) :
    ¬ DimLE X (S.overhead l - 1)
  /-- If through a thin orbit closure, any full choice of the matrices
  extending such a point is basic. -/
  through {l : ℕ} [NeZero l]
    {X : Space R.k} (c : Charted X) (d : DimLE X (S.overhead l))
    {f : X ⟶ S.atlas l} (hf : ClosedImm f)
    (s : (S.gd l).Stable (Set.range (ptMap f))) (x : X (baseAlg R.k))
    (y : S.atlas ⊤ (baseAlg R.k)) (e : (S.forget le_top).app y = f.app x) :
    ∃ b : Badge S (baseAlg R.k), b.data = y
  /-- Conversely a fully marked point comes from such a thin orbit
  closure at all sufficiently large levels. -/
  eventual (b : Badge S (baseAlg R.k)) :
    ∃ l₀, ∀ l : ℕ, l₀ ≤ l →
      ∃ (X : Space R.k) (f : X ⟶ S.atlas l), Charted X ∧ DimLE X (S.overhead l) ∧
      ClosedImm f ∧ (S.gd l).Stable (Set.range (ptMap f)) ∧
      (∃ x, f.app x = b.low l)
  /-- Alignment at a badge: any sufficiently deep perturbation
  is obtained by a deep full actor. -/
  align (b : Badge S (baseAlg R.k)) (l : ℕ) :
    ∃ m : ℕ, ∀ x : S.atlas ⊤ (baseAlg R.k), (S.forget le_top).app x = b.low m →
      ∃ a, ∃ h : Actor.Fits a 0, h.act b.data = x ∧
        Actor.lower (m := l) le_top a = 1
  stabilizer (b : Badge S (baseAlg R.k)) :
    IsCO b.stabilizer
  deep (b : Badge S (baseAlg R.k)) (l : ℕ) :
    ∃ U : Set R.JAll, IsOpen U ∧ 1 ∈ U ∧
      ∀ j ∈ U, ∃ a h, j • b = b.act a h ∧ Actor.lower (m := l) le_top a = 1

  through_plus {l : ℕ} [NeZero l]
    {X : Space R.k} (c : Charted X) (d : DimLE X (S.overhead l + 1))
    {f : X ⟶ S.atlas l} (hf : ClosedImm f)
    (s : (S.gd l).Stable (Set.range (ptMap f)))
    {A : R.Alg} [PerfectRing A R.p] (hA : VClosed A)
    (y : S.atlas ⊤ A) (hy : ∀ P, point ((S.forget (m := l) le_top).app y) P ∈
      Set.range (ptMap f)) :
    ∃ b : Badge S A, b.data = y
  eventual_all :
    ∃ l₀, ∀ l : ℕ, l₀ ≤ l → ∀ b : Badge S (baseAlg R.k),
      ∃ (X : Space R.k) (f : X ⟶ S.atlas l), Charted X ∧ DimLE X (S.overhead l) ∧
      ClosedImm f ∧ (S.gd l).Stable (Set.range (ptMap f)) ∧
      (∃ x, f.app x = b.low l)
  clear : ∃ (a : ℤ) (l₀ : ℕ), ∀ l : ℕ∞, (l₀ : ℕ∞) ≤ l → S.Clear l a
  align_all (l : ℕ) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
      (b : Badge S (CommAlgCat.of R.k K))
      (x : S.atlas ⊤ (CommAlgCat.of R.k K)),
      (S.forget le_top).app x = b.low m →
      ∃ a, ∃ h : Actor.Fits a 0, h.act b.data = x ∧
        Actor.lower (m := l) le_top a = 1

/-- Transitivity on any irreducible stage of dimension at most that of
a thin orbit closure, including with full lifts. For an equivariant map
`f` to the residual atlas an actor fitting zero acts on the points. -/
class CrossingLaw : Prop where
  transitive {l : ℕ} [NeZero l]
    {X : Space R.k} (c : Charted X) (d : DimLE X (S.overhead l)) (hi : IrreducibleSpace X.Pt)
    {q : X ⟶ S.inputs} {P : Reframe l q} {f : X ⟶ S.atlas l}
    (e : P.Equivariant (S.atlasAct l) f)
    (x x' : X (baseAlg R.k))
    (y y' : S.atlas ⊤ (baseAlg R.k))
    (hx : (S.forget le_top).app y = f.app x)
    (hx' : (S.forget le_top).app y' = f.app x') :
    ∃ a, ∃ h : Actor.Fits a 0, h.act y = y' ∧
      P.act (Actor.lower le_top a) x (by rw [← e.inputs]; exact h.lower _) = x'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
