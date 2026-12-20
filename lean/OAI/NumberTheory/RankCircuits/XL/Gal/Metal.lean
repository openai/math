module

public import OAI.NumberTheory.RankCircuits.XL.North.Seal
public import OAI.NumberTheory.RankCircuits.XL.Gal.Color
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Module.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open Module
variable {p : Nat.Primes}

lemma ball_lattice {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (E : Submodule ℚ_[p] V) [FiniteDimensional ℚ_[p] E] :
    ∃ M : Submodule ℤ_[p] V, M.FG ∧ ∀ x ∈ E, ‖x‖ ≤ 1 → x ∈ M := by
  let b := finBasis ℚ_[p] E
  let f i := LinearMap.toContinuousLinearMap (b.coord i)
  choose c hc using fun i => NormedField.exists_lt_norm ℚ_[p] ‖f i‖
  refine ⟨Submodule.span _ (Set.range fun i => c i • (b i).val),
    Submodule.fg_span (Set.finite_range _), fun x hx h => ?_⟩
  let y : E := ⟨x,hx⟩
  change y.val ∈ _
  rw [← b.sum_repr y, Submodule.coe_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have hn : 0 < ‖c i‖ := (norm_nonneg (f i)).trans_lt (hc i)
  have ha : ‖f i y / c i‖ ≤ 1 := by
    rw [norm_div, div_le_one hn]
    exact ((f i).le_opNorm y).trans
      ((mul_le_of_le_one_right (norm_nonneg (f i)) h).trans (hc i).le)
  let a : ℤ_[p] := ⟨_, ha⟩
  have e : f i y = algebraMap ℤ_[p] ℚ_[p] a * c i := by
    rw [PadicInt.algebraMap_apply]
    exact (div_mul_cancel₀ _ (norm_pos_iff.mp hn)).symm
  change f i y • (b i).val ∈ _
  rw [e, mul_smul, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

open IsUltrametricDist

variable {ι : Type*}

/-- Sample ring with values in prescribed local fields. -/
def mint (E : ι → IntermediateField ℚ_[p] (QL p)) :
    Subalgebra ℤ_[p] (ι → QL p) where
  carrier := {x | ∀ i, x i ∈ E i ∧ ‖x i‖ ≤ 1}
  algebraMap_mem' a i := by
    change ink p a ∈ E i ∧ ‖ink p a‖ ≤ 1
    rw [ink_norm, ink, IsScalarTower.algebraMap_apply _ ℚ_[p]]
    exact ⟨(E i).algebraMap_mem _, PadicInt.norm_le_one _⟩
  add_mem' {x y} hx hy i :=
    ⟨(E i).add_mem (hx i).1 (hy i).1,
      (norm_add_le_max ..).trans (max_le (hx i).2 (hy i).2)⟩
  mul_mem' {x y} hx hy i :=
    ⟨(E i).mul_mem (hx i).1 (hy i).1,
      (norm_mul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hx i).2 (norm_nonneg _) (hy i).2)⟩

lemma mem_mint {E : ι → IntermediateField ℚ_[p] (QL p)} {x : ι → QL p} :
    x ∈ mint E ↔ ∀ i, x i ∈ E i ∧ ‖x i‖ ≤ 1 := Iff.rfl

lemma mint_fg [Finite ι] (E : ι → IntermediateField ℚ_[p] (QL p))
    (h : ∀ i, FiniteDimensional ℚ_[p] (E i)) :
    (mint E).toSubmodule.FG := by
  let F i := (E i).toSubalgebra.toSubmodule
  have (i : ι) : FiniteDimensional ℚ_[p] (F i) := h i
  choose M hM hx using fun i => ball_lattice (F i)
  refine (Submodule.fg_pi hM).of_le fun x hm i _ => ?_
  have hi := mem_mint.mp hm i
  exact hx i _ hi.1 hi.2

lemma sample_fg [Finite ι] {s : Set (ι → QL p)}
    (hs : s.Finite) (h : ∀ x ∈ s, ∀ i, ‖x i‖ ≤ 1) :
    (Algebra.adjoin ℤ_[p] s).toSubmodule.FG := by
  let E i := IntermediateField.adjoin ℚ_[p] ((fun x => x i) '' s)
  have fin (i) : FiniteDimensional ℚ_[p] (E i) := by
    have : Finite ((fun x => x i) '' s) := hs.image _
    exact IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  apply (mint_fg E fin).of_le
  change Algebra.adjoin ℤ_[p] s ≤ mint E
  exact Algebra.adjoin_le (fun x hx => mem_mint.mpr fun i =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩, h x hx i⟩)

lemma sample_compact {R : Subalgebra ℤ_[p] (ι → QL p)} (h : R.toSubmodule.FG) :
    IsCompact (R : Set (ι → QL p)) := by
  exact Submodule.isCompact_of_fg h

end OAI.NumberTheory.RankCircuits.XL.Gal
