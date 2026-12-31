module

public import OAI.NumberTheory.Langlands.LatticeModifications.LoomEuler
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.AG.GrassExpansion
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.SplitSlices
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.CarpetExpansion
import OAI.NumberTheory.Langlands.AG.Literal
import OAI.NumberTheory.Langlands.AG.Top
import OAI.NumberTheory.Langlands.AG.GrassTower.GrassProperties
import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard

/-!
# Integrating the nilradical Euler class

Expansion on sliced bundles for which Chern classes map to distinct
weights. To carry this over to bundles on a point, use slices on the
torus and the localization formula setup there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChernAPI k] {X : Space k}
  {n : ℕ} {E : Type} {w : List (Step n E)}
  {K : Type 1} [Field K] {φ : A X →+* K} {z : E → Fin n → K}

namespace Mosaic
variable (a : Mosaic w) {M : E → QC X}
  {s : ∀ e, Slices (M e) (Fin n)}

private lemma hom_weight (h : ∀ e, (s e).Weight φ (z e))
    (l : a.Levels) (x : a.Stripes l) :
    φ (c1 (a.stripeHom s l x)) = -1 *
      (z x.1.val.factor x.2.val.1 - z x.1.val.factor x.2.val.2) := by
  rw [show c1 (a.stripeHom s l x) = _ from c1_homObj .., map_sub,
    neg_one_mul, neg_sub, ← (h _).1, ← (h _).1]
  rfl

private lemma section_weight (h : ∀ e, (s e).Weight φ (z e)) (l : a.Levels) :
    φ (A.pull (a.carpetSection s l) (chern (a.nilradical M) a.dim)) =
      (-1)^a.dim * a.euler z l := by
  rw [← chern_pull (a.hasRank_nilradical M).isBundle]
  have htop := BK.top _ _ (a.cl_stripes s l)
  rw [a.stripes_card] at htop
  refine (congrArg φ htop).trans ?_
  rw [map_prod]
  simp_rw [a.hom_weight h, Finset.prod_mul_distrib,
    a.prod_stripes, Finset.prod_const, Finset.card_univ, a.stripes_card]

variable [ProperCancel (Space k)] [GrassChowAPI k] [GrassExpansionAPI k] [FlatBasic k]

lemma loom_eq (h : ∀ e, (s e).Weight φ (z e)) (hφ : Function.Injective φ) :
    (flatOp (a.loom M)).integral (chern (a.nilradical M) a.dim) = a.selfScalar • 1 := by
  classical
  have pr := (a.tower_loom M (fun e => by simpa using (s e).hasRank)).proper
  apply hφ
  rw [Op.integral_def, ((a.carpet_expansion s h).cap pr.rep _).integral pr]
  simp_rw [a.section_weight h]
  have ne := a.euler_ne (fun e => (h e).2)
  simp_rw [mul_comm ((-1 : K)^a.dim), ← mul_assoc,
    inv_mul_cancel₀ (ne _), one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [selfScalar, Algebra.smul_def]
  simp [Nat.card_eq_fintype_card, mul_comm]

end Mosaic

variable [ProperCancel (Space k)] [GrassChowAPI k] [GrassExpansionAPI k] [FlatBasic k]

lemma LoomEulerLaw.of_slices {M : E → QC X} {s : ∀ e, Slices (M e) (Fin n)}
    (h : ∀ e, (s e).Weight φ (z e)) (hφ : Function.Injective φ) (x : pt k ⟶ X) :
    LoomEulerLaw k n E where
  integral a N hn := by
    choose M' s' h' he using fun e => (h e).literal x (N := N e) (by simpa using hn e)
    rw [← funext he]
    have g := a.tower_loom M' (fun e => by simpa using (s' e).hasRank)
    have r := congrArg (A.pull x) (a.loom_eq h' hφ)
    rw [Op.pull_integral _ g.proper (a.spool_square M' x), flatOp_base g.flat,
      ← chern_pull (a.hasRank_nilradical _).isBundle, map_smul,map_one] at r
    exact r

theorem LoomEulerLaw.of_formula (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [Finite E] [ChainOrientation p k n E] [CorrMatrix p k n E]
    [MatrixFormula p k n E] : LoomEulerLaw k n E := by
  obtain ⟨K,_,φ,ι,f⟩ := MatrixFormula.exists_formula (p := p) (k := k) (n := n) (E := E)
  exact .of_slices (f.weight 0) f.inj (latSpace.stdHom ..)

end OAI.NumberTheory.Langlands.LatticeModifications
