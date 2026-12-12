module

public import OAI.NumberTheory.Vojta.Comparison.GeneralType
public import OAI.NumberTheory.Vojta.Geometry.Numerical.PseudoeffectiveCone
import OAI.NumberTheory.Vojta.Geometry.Numerical.ThresholdInvariance
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Numerical equivalence and pseudoeffectivity -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (thresholdComparison)
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

private lemma mult_eq (e : M ≅ sheaf L) (s : Γ(M, ⊤)) :
    mult M s = (fun x => Module.length (X.Os x) (X.Os x ⧸ Ideal.span {raw e s x})) := by
  funext x
  let Q : Ideal (O x) := Ideal.span {(raw e s x : O x)}
  refine (Submodule.Quotient.equiv _ Q (coord e x) ?_).length_eq
  rw [Submodule.map_span, Set.image_singleton]
  exact congrArg (fun a => Submodule.span (O x) {a}) (raw_coord ..)

private lemma zeros_eq (e : M ≅ sheaf L) (s : Γ(M, ⊤)) :
    zeros M s = Geometry.Numerical.zeros (raw e s) := by
  rw [zeros, mult_eq e]
  rfl

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (π : X ⟶ sp k) [IsIntegral X] [IsProjective π]

section Curve

variable (hd : topologicalKrullDim X = 1)
include π hd

private lemma section_deg_eq (h : Represents L M) {s : Γ(M, ⊤)} (hs : s ≠ 0) :
    Geometry.Numerical.degree L = zeros M s := by
  obtain ⟨e⟩ := h
  rw [zeros_eq e]
  exact (thresholdComparison π).degree_section hd L _ (raw_reg e s)
    ((raw_ne_zero e s).mpr hs)

private lemma isDegree_iff (h : Represents L M) (d : ℤ) :
    IsDegree M d ↔ Geometry.Numerical.degree L = d := by
  constructor
  · rintro ⟨_, hN, _, _, hs, ht, rfl⟩
    obtain ⟨_, hN⟩ := isLine_iff_exists_representation.mp hN
    rw [← section_deg_eq π hd (h.mul hN) hs, ← section_deg_eq π hd hN ht,
      (thresholdComparison π).degree_mul hd, add_sub_cancel_right]
  · intro eq
    obtain ⟨B, s, t, rs, ns, rt, nt, ed⟩ :=
      ((thresholdComparison π).degree_def hd _ d).mpr eq
    obtain ⟨e⟩ := h.mul (represents_sheaf B)
    obtain ⟨g⟩ := represents_sheaf B
    obtain ⟨s, rfl⟩ := lift_global e rs
    obtain ⟨t, rfl⟩ := lift_global g rt
    let x : X := Classical.ofNonempty
    refine ⟨_, (represents_sheaf B).line, s, t, (raw_ne_zero e _).mp fun h => ns x (congrFun h x),
      (raw_ne_zero g _).mp fun h => nt x (congrFun h x), ?_⟩
    rw [zeros_eq e, zeros_eq g]
    exact ed

private lemma degree_eq (h : Represents L M) :
    degree M = Geometry.Numerical.degree L :=
  ((isDegree_iff π hd h _).mp (Classical.epsilon_spec
    ⟨_, (isDegree_iff π hd h _).mpr rfl⟩)).symm

private theorem curveFacts : CurveFacts X where
  finite M h s hs := by
    obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    rw [mult_eq e]
    exact (thresholdComparison π).zeros_finite hd L _ (raw_reg e s)
      ((raw_ne_zero e s).mpr hs)
  degree_iff _ h d := by
    obtain ⟨_, r⟩ := isLine_iff_exists_representation.mp h
    rw [isDegree_iff π hd r, degree_eq π hd r]
  section_deg _ h _ hs := by
    obtain ⟨_, r⟩ := isLine_iff_exists_representation.mp h
    exact (degree_eq π hd r).trans (section_deg_eq π hd r hs)
  tensor_deg _ _ h h' := by
    obtain ⟨_, r⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨_, r'⟩ := isLine_iff_exists_representation.mp h'
    rw [degree_eq π hd (r.mul r'), degree_eq π hd r, degree_eq π hd r']
    exact (thresholdComparison π).degree_mul hd _ _
  iso _ _ h e := by
    obtain ⟨_, r⟩ := isLine_iff_exists_representation.mp h
    rw [degree_eq π hd r, degree_eq π hd (r.trans e)]

end Curve

attribute [local instance] IsProjective.of_isClosedImmersion

/-- Reindex numerical tests. -/
def toTest (c : Curve X) : Geometry.Numerical.Test X :=
  { c with }

def send : ↥(Geometry.NOne X) →ₗ[ℝ] (Curve X → ℝ) where
  toFun v c := v.val (toTest c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include π

omit [IsIntegral X] in
private lemma num_eq (h : Represents L M) :
    numClass M = send (Geometry.numClass L) := by
  funext c
  have := c.integral
  have := c.closed
  exact congrArg (fun d : ℤ => (d : ℝ)) (degree_eq (c.i ≫ π) c.dim (h.pull c.i))

theorem numerical : NumericalFacts X where
  curve := curveFacts π
  curves M h a b e := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    rw [num_eq π h]
    exact (thresholdComparison π).curves _ (toTest a) (toTest b) e
  num _ _ h h' := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨_, h'⟩ := isLine_iff_exists_representation.mp h'
    rw [num_eq π (h.mul h'), num_eq π h, num_eq π h',
      (thresholdComparison π).num_mul, map_add]
  iso _ _ h e := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    rw [num_eq π h, num_eq π (h.trans e)]
  finite_dim := by
    have := (thresholdComparison π).finite_dim
    refine Submodule.finiteDimensional_of_le (S₂ := send.range) (Submodule.span_le.mpr ?_)
    rintro _ ⟨_, h, rfl⟩
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    exact ⟨_, (num_eq π h).symm⟩

private lemma gens_eq :
    numClass '' {M : X.Modules | ∃ D, IsEffectiveCartier D ∧ LineOf D M} =
      send '' (Geometry.numClass '' Set.ofPred Geometry.Eff) := by
  rw [(thresholdComparison π).eff_cartier]
  ext v
  constructor
  · rintro ⟨_, ⟨D, h, l⟩, rfl⟩
    exact ⟨_, ⟨D, (effectiveCartier_iff D).mp h, rfl⟩, (num_eq π ((lineOf_iff h).mp l)).symm⟩
  · rintro ⟨_, ⟨D, h, rfl⟩, rfl⟩
    have e := (effectiveCartier_iff D).mpr h
    exact ⟨_, ⟨D, e, (lineOf_iff e).mpr (represents_sheaf _)⟩, num_eq π (represents_sheaf _)⟩

private lemma pseudoeff_eq :
    Geometry.pseudoeffective X = send ⁻¹' pseudoeff X := by
  have := (thresholdComparison π).finite_dim
  have h : Topology.IsClosedEmbedding (send (X := X)) :=
    LinearMap.isClosedEmbedding_of_injective <| LinearMap.ker_eq_bot.mpr <|
      fun _ _ h => Subtype.ext <| funext fun t => congrFun h { t with }
  rw [Geometry.pseudoeffective, (thresholdComparison π).topology,
    h.isInducing.closure_eq_preimage_closure_image, pseudoeff, gens_eq π]
  let f := (send (X := X)).restrictScalars {t : ℝ // 0 ≤ t}
  change send ⁻¹' closure
    ((Submodule.span _ (Geometry.numClass '' Set.ofPred Geometry.Eff)).map f : Set (Curve X → ℝ)) = _
  rw [Submodule.map_span]
  rfl

def slopes' (L H : X.Line) : Set ℝ :=
  {t | 0 ≤ t ∧ Geometry.numClass L - t • Geometry.numClass H ∈ Geometry.pseudoeffective X}

lemma slopes_eq (h : Represents L M) (h' : Represents L' N) : slopes M N = slopes' L L' := by
  simp only [slopes, slopes', num_eq π h, num_eq π h', pseudoeff_eq π, Set.mem_preimage,
    map_sub, map_smul]

end OAI.NumberTheory.Vojta.Comparison
