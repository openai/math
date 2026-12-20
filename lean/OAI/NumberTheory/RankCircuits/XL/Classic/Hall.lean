module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Volume
public import OAI.NumberTheory.RankCircuits.XL.Classic.Action
public import OAI.NumberTheory.RankCircuits.XL.Auto.Rational
public import Mathlib.MeasureTheory.Group.ModularCharacter
import OAI.NumberTheory.RankCircuits.XL.Auto.Strong

/-! The adelic modular hall. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
namespace Floor
open MeasureTheory Set TopologicalSpace Topology Auto UpperHalfPlane ModularGroup
open scoped ENNReal

scoped instance : Countable QG :=
  Function.Injective.countable (f := fun g i j => (rational g).val i j) fun _ _ h =>
    QG.ext (GL2.toGL.injective (Units.ext h))

theorem secondKA : SecondCountableTopology KA := by
  have (q : Nat.Primes) : SecondCountableTopology (Kq q) := by
    let f : Kq q → Fin 2 → Fin 2 → ℤ_[q] := GL2.mat
    have h : Continuous f := GL2.continuous_mat
    have hi : Function.Injective f := fun _ _ h => GL2.toGL.injective (Units.ext h)
    exact (h.isClosedEmbedding hi).isInducing.secondCountableTopology
  infer_instance

scoped instance : SecondCountableTopology GA := by
  have := secondKA
  let f (g : QG) (k : KA) := irat g * ig k
  have hf (g) : IsOpenEmbedding (f g) :=
    (Homeomorph.mulLeft (irat g)).isOpenEmbedding.comp isOpenEmbedding_ig
  have (g : QG) : SecondCountableTopology (range (f g)) :=
    (hf g).isEmbedding.toHomeomorph.symm.isInducing.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (fun g => (hf g).isOpen_range) ?_
  exact eq_univ_of_forall fun x => mem_iUnion.mpr (factor_irat_ig x)

scoped instance : MeasurableSpace GA := borel GA
scoped instance : BorelSpace GA := ⟨rfl⟩

abbrev X := ℍ × GA
abbrev μ : Measure X := volume.prod MeasureTheory.Measure.haar

scoped instance : SMul QG X := ⟨fun g x => (arch g • x.1, irat g * x.2)⟩

@[simp] theorem fst_smul (g : QG) (x : X) : (g • x).1 = arch g • x.1 := rfl
@[simp] theorem snd_smul (g : QG) (x : X) : (g • x).2 = irat g * x.2 := rfl

scoped instance : MulAction QG X where
  one_smul x := by apply Prod.ext <;> simp
  mul_smul g h x := by apply Prod.ext <;> simp [mul_assoc, mul_smul]

scoped instance : ContinuousConstSMul QG X :=
  ⟨fun g => (continuous_fst.const_smul (arch g)).prodMk
    (continuous_const.mul continuous_snd)⟩

theorem free (x : X) : Function.Injective (fun g : QG => g • x) :=
  fun _ _ h => irat_injective <| mul_right_cancel (congrArg Prod.snd h)

scoped instance : SMulInvariantMeasure QG X μ := by
  have h (g : QG) : MeasurePreserving (g • ·) μ μ :=
    (measurePreserving_smul (arch g) volume).prod
      (measurePreserving_smul (irat g) Measure.haar)
  constructor; intro g s hs
  exact (h g).measure_preimage hs.nullMeasurableSet

scoped instance : μ.IsOpenPosMeasure := by
  have := volume_open
  unfold μ; infer_instance

def box : Set X := fd ×ˢ range ig

theorem measurableBox : MeasurableSet box :=
  isClosed_fd.measurableSet.prod isOpenEmbedding_ig.isOpen_range.measurableSet

theorem finiteBox : μ box < ∞ := by
  rw [μ, box, Measure.prod_prod]
  exact ENNReal.mul_lt_top volume_fd (isCompact_range continuous_ig).measure_lt_top

theorem coverBox (x : X) : ∃ g : QG, g • x ∈ box := by
  obtain ⟨g,k,h⟩ := factor_irat_ig x.2
  obtain ⟨γ,hγ⟩ := exists_smul_mem_fd (g⁻¹ • x).1
  refine ⟨sgQ γ * g⁻¹, ?_⟩
  rw [mul_smul]
  constructor
  · rw [fst_smul, arch_sgQ]; exact hγ
  · refine ⟨sgK γ * k, ?_⟩
    rw [map_mul, snd_smul, snd_smul, irat_sgQ, map_inv, ← h, inv_mul_cancel_left]

private theorem finite_fd (z : ℍ) (hz : z ∈ fd) : Set.Finite {g : SG | g • z ∈ fd} := by
  have aux : ∀ {P : SG → Prop}, (∀ g : SG, g • z ∈ fd → P g) →
      Set.Finite {g | P g} → Set.Finite {g : SG | g • z ∈ fd} :=
    fun {_} h fin => fin.subset h
  refine aux (fun g => cases_of_mem_fd_smul_mem_fd hz) ?_
  simp only [Set.ofPred_or, Set.ofPred_and, Set.ofPred_eq_eq_singleton]
  repeat' first | apply Set.Finite.union | apply Set.Finite.inter_of_left | exact finite_singleton _

theorem finiteReturns {x : X} (hx : x ∈ box) : Set.Finite {g : QG | g • x ∈ box} := by
  refine ((finite_fd x.1 hx.1).image sgQ).subset ?_
  rintro g ⟨h1,h2⟩
  have h := ig.range.mul_mem h2 (ig.range.inv_mem hx.2)
  rw [snd_smul, mul_inv_cancel_right] at h
  obtain ⟨γ,rfl⟩ := (irat_mem_range_ig g).mp h
  rw [fst_smul, arch_sgQ] at h1
  exact ⟨γ,h1,rfl⟩

end Floor
end OAI.NumberTheory.RankCircuits.XL.Classic
