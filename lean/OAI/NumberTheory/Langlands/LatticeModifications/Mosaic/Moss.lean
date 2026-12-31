module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Moss: standard fiber and dyeing tile classes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open _root_.CategoryTheory AG Space MvPolynomial

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)

/-- Standard fiber of the tile. -/
def moss : Space k := pb (a.tileBase p k) (latSpace.stdHom ..)

def mossTile : a.moss p k ⟶ a.tile p k := pb.fst ..

lemma moss_pb :
    IsPullback (a.mossTile p k) (toPt _) (a.tileBase p k) (latSpace.stdHom ..) :=
  pb.isPullback ..

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Finite E]
variable {X Y : Space k}

def tint (f : X ⟶ a.tile p k) (i : Fin w.length) : A X :=
  A.pull (f ≫ a.tileChain p k)
    (if (w.get i).down then chain.H p k w i else -chain.H p k w i)

lemma pull_tint (f : X ⟶ a.tile p k) (i : Fin w.length) (g : Y ⟶ X) :
    A.pull g (a.tint p k f i) = a.tint p k (g ≫ f) i := by
  rw [tint, tint, Category.assoc, ← A.pull_comp]

def dye (f : X ⟶ a.tile p k) : MvPolynomial (Fin w.length) ℚ →ₐ[ℚ] A X :=
  aeval (a.tint p k f)

lemma pull_dye (f : X ⟶ a.tile p k) (χ) (g : Y ⟶ X) :
    A.pull g (a.dye p k f χ) = a.dye p k (g ≫ f) χ := by
  rw [dye, dye, ← AlgHom.comp_apply, comp_aeval]; simp_rw [pull_tint]

omit [Orientation k] in
lemma aeval_degree {ι : Type*} (x : ι → A X) (hx : ∀ i, (x i).HasDegree 1)
    {χ : MvPolynomial ι ℚ} {q : ℕ} (h : χ.IsHomogeneous q) :
    (aeval x χ).HasDegree q := by
  classical
  rw [χ.as_sum, map_sum, ← Op.mem_graded]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [Op.mem_graded, h.degree_eq_sum_deg_support hv, Finsupp.prod]
  generalize v.support = s
  induction s using Finset.induction with
  | empty => simpa using Op.HasDegree.one X
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add]
    exact Op.HasDegree.mul (by simpa using (hx i).pow (v i)) ih

lemma tint_degree [ChernAPI k] (f : X ⟶ a.tile p k) (i) :
    (a.tint p k f i).HasDegree 1 := by
  unfold tint
  refine Op.HasDegree.pull ?_ _
  have h := chain.H_degree p k w i
  split
  · exact h
  · exact (Op.graded _ 1).neg_mem h

lemma dye_degree [ChernAPI k] (f : X ⟶ a.tile p k)
    {χ : MvPolynomial (Fin w.length) ℚ} {q : ℕ} (h : χ.IsHomogeneous q) :
    (a.dye p k f χ).HasDegree q :=
  aeval_degree k _ (a.tint_degree p k f) h

variable [TileOrientation p k n E]

def mossOrient : Op (toPt (a.moss p k)) := (a.tileOrient p k).base (a.moss_pb ..)

variable (n E) in
/-- All fiber classes are edge polynomials; integration is fiber-independent. -/
class MossLaw : Prop where
  represent {w : List (Step n E)} (a : Mosaic w)
    {X : Space k} {f : X ⟶ a.tile p k} {z : pt k ⟶ latSpace p k n E}
    (h : IsPullback f (toPt _) (a.tileBase p k) z)
    {q : ℕ} {r : A X} (hr : r.HasDegree q) :
      ∃ ξ : MvPolynomial (Fin w.length) ℚ, ξ.IsHomogeneous q ∧ a.dye p k f ξ = r
  integral_eq {w : List (Step n E)} (a : Mosaic w)
    {X : Space k} {f : X ⟶ a.tile p k} {z : pt k ⟶ latSpace p k n E}
    (h : IsPullback f (toPt _) (a.tileBase p k) z) (χ) :
      ((a.tileOrient p k).base h).integral (a.dye p k f χ) =
        (a.mossOrient p k).integral (a.dye p k (a.mossTile p k) χ)

variable [ChainOrientation p k n E]

def imprint : MvPolynomial (Fin w.length) ℚ →ₗ[ℚ] Corr p k [] w :=
  (a.lobe p k).create.comp
    ((Op.thenAsₗ (Category.id_comp _) (a.tileOrient p k)).comp
      (a.dye p k (𝟙 _)).toLinearMap)

lemma imprint_apply (χ) : a.imprint p k χ =
    (a.lobe p k).create
      (without_expected_type (a.tileOrient p k).thenAs (a.dye p k (𝟙 _) χ) (Category.id_comp _)) :=
  rfl

variable [TileOrientationLaws p k n E]

lemma imprint_one : a.imprint p k 1 = a.create p k := by
  rw [imprint_apply, map_one, A.one_def, Op.thenAs_unit _ (a.tileBase_proper ..).rep]
  rfl

variable [ChainOrientationLaws p k n E] [PairProper p k n E]

lemma imprint_degree [ChernAPI k]
    {χ : MvPolynomial (Fin w.length) ℚ} {q : ℕ} (h : χ.IsHomogeneous q) :
    (a.imprint p k χ).HasDegree (-a.dim + (q:ℤ)) :=
  (a.lobe p k).create_degree
    ((a.tileOrient_strong ..).degree.thenAs (a.dye_degree p k _ h) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
