module

public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import OAI.NumberTheory.Transcendence.Arith.Local.Adic
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Coefficients

For finite coefficients work with `F : IntermediateField ℚ_[p] (Qpbar p)`
and usually `[FiniteDimensional ℚ_[p] F]`. Then `integers F` has the expected
instances (finite over ℤ_[p], DVR, adic complete, local maps along towers).

**Open `Arith.Local`.** See headers `Arith.Local.Basic`, `Arith.Local.Adic`
for strong instance and norm APIs, possible diamonds, etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Matrix

open IsLocalRing

section
variable (K : Type*) [NormedField K] [IsUltrametricDist K]

scoped instance : TopologicalSpace (res K) :=
  inferInstanceAs (TopologicalSpace ((integers K) ⧸ maximalIdeal (integers K)))

@[scoped fun_prop]
lemma continuous_residue : Continuous (residue (integers K)) :=
  (QuotientRing.isOpenQuotientMap_mk _).continuous

scoped instance : DiscreteTopology (res K) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  apply (QuotientRing.isOpenQuotientMap_mk (maximalIdeal (integers K))).isQuotientMap.isOpen_preimage.mp
  obtain ⟨x, rfl⟩ := residue_surjective x
  change IsOpen {y | residue _ y = residue _ x}
  simp_rw [residue_eq_iff_norm]
  exact isOpen_lt (by fun_prop) continuous_const

end

variable (p : Nat.Primes)

/-- An intermediate field of coefficients. -/
abbrev CoeffField := IntermediateField ℚ_[p] (Qpbar p)

variable {p} (F : CoeffField p)

scoped instance : Algebra (ZMod p) (res F) :=
  (ZMod.castHom dvd_rfl (res F)).toAlgebra

scoped instance : IsScalarTower (ZMod p) (res F) (kBar p) :=
  .of_algebraMap_eq' (Subsingleton.elim ..)

scoped instance : Algebra.IsAlgebraic (ZMod p) (kBar p) := by
  let : Algebra (ZMod p) (res ℚ_[p]) := (resQpEquiv p).symm.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) (res ℚ_[p]) (kBar p) := .of_algebraMap_eq' (Subsingleton.elim ..)
  have : Module.Finite (ZMod p) (res ℚ_[p]) := Module.Finite.of_finite
  exact Algebra.IsAlgebraic.trans _ (res ℚ_[p]) _

scoped instance : IsAlgClosure (ZMod p) (kBar p) :=
  ⟨inferInstance, inferInstance⟩

open Filter Topology in
@[scoped fun_prop]
lemma continuous_toZMod {p : ℕ} [Fact p.Prime] : Continuous (PadicInt.toZMod (p := p)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  refine (tendsto_const_nhds (x := PadicInt.toZMod x)).congr' ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  symm
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact (mem_maximalIdeal_iff_norm (K := ℚ_[p])).mpr hy

variable (p)
lemma residue_algebraMap_zp (K : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [Algebra (ZMod p) (res K)] (x : ℤ_[p]) :
    residue _ (algebraMap ℤ_[p] (integers K) x) = algebraMap _ (res K) (PadicInt.toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_residue K).comp (continuous_algebraMap ..))
      (continuous_of_discreteTopology.comp continuous_toZMod)) ?_
  simp

/-! ### Putting data over sufficiently large finite coefficient fields -/

open Filter

/-- The filter of "all sufficiently large finite coefficient fields". -/
def largeCoeff : Filter (CoeffField p) where
  sets := {s | ∃ F : CoeffField p, FiniteDimensional ℚ_[p] F ∧
    ∀ G ≥ F, FiniteDimensional ℚ_[p] G → G ∈ s}
  univ_sets := ⟨⊥, by infer_instance, by simp⟩
  sets_of_superset := by
    rintro s t ⟨F, hf, h⟩ hst
    exact ⟨F, hf, fun G le hg ↦ hst (h G le hg)⟩
  inter_sets := by
    rintro s t ⟨F, hf, h⟩ ⟨G, hg, h'⟩
    exact ⟨F ⊔ G, by infer_instance, fun H le hH ↦
      ⟨h H (le_sup_left.trans le) hH, h' H (le_sup_right.trans le) hH⟩⟩

variable {p}

lemma eventually_largeCoeff {P : CoeffField p → Prop} :
    (∀ᶠ F in largeCoeff p, P F) ↔ ∃ F : CoeffField p, FiniteDimensional ℚ_[p] F ∧
      ∀ G ≥ F, FiniteDimensional ℚ_[p] G → P G := .rfl

instance : (largeCoeff p).NeBot := by
  refine .mk (mt Filter.empty_mem_iff_bot.mpr ?_)
  rintro ⟨F, hf, h⟩
  exact h F le_rfl hf

lemma largeCoeff_fd (p : Nat.Primes) :
    ∀ᶠ (F : CoeffField p) in largeCoeff p, FiniteDimensional ℚ_[p] F :=
  ⟨⊥, by infer_instance, fun _ _ hf ↦ hf⟩

lemma largeCoeff_ge [FiniteDimensional ℚ_[p] F] : ∀ᶠ G in largeCoeff p, G ≥ F :=
  ⟨F, by infer_instance, fun _ h _ ↦ h⟩

lemma largeCoeff_mem (x : Qpbar p) : ∀ᶠ F in largeCoeff p, x ∈ F :=
  ⟨IntermediateField.adjoin _ {x},
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y,
    fun _ h _ ↦ h (IntermediateField.subset_adjoin _ _ rfl)⟩

lemma range_algebraMap_integers_iff (x : OBar p) :
    x ∈ Set.range (algebraMap (integers F) (OBar p)) ↔ (x : Qpbar p) ∈ F :=
  ⟨by rintro ⟨x, rfl⟩; exact x.val.prop, fun hx ↦ ⟨⟨⟨x, hx⟩, x.prop⟩, rfl⟩⟩

lemma largeCoeff_mem_int (x : OBar p) :
    ∀ᶠ (F : CoeffField p) in largeCoeff p,
      x ∈ Set.range (algebraMap (integers F) (OBar p)) := by
  simp_rw [range_algebraMap_integers_iff]
  exact largeCoeff_mem _

lemma largeCoeff_mem_res (x : kBar p) :
    ∀ᶠ (F : CoeffField p) in largeCoeff p,
      x ∈ Set.range (algebraMap (res F) (kBar p)) := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [largeCoeff_mem_int x] with F h
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, ResidueField.algebraMap_residue _⟩

end OAI.NumberTheory.Transcendence.Modularity
