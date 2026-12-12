module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Vojta.Geometry.Numerical.PseudoeffectiveCone
public import OAI.NumberTheory.Vojta.Geometry.Numerical.RestrictionInequalities
import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.RingTheory.LocalRing.Length

/-!
# Degree of the zero divisor

On an integral projective curve (possibly singular), identify the degree of
the zero divisor of a nonzero section with the dimension of the space of
sections of any line on the zero scheme.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped ENat

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}

variable (k) in
open IsLocalRing in
theorem length_eq_local (R : Type) [CommRing R] [IsLocalRing R]
    [Algebra k R] [Module.Finite k R] :
    Module.length R R = Module.finrank k R := by
  have : Module.Finite k (ResidueField R) := Module.Finite.trans R _
  have e : Module.length (ResidueField k) (ResidueField R) = 1 := by
    rw [← Module.length_eq_of_surjective (residue_surjective (R := k)),
      Module.length_eq_of_surjective (R := ResidueField R)
        IsAlgClosed.algebraMap_bijective_of_isIntegral.2,
      Module.length_eq_one]
  rw [← Module.length_eq_finrank, length_restrictScalars k R R, e, mul_one]

theorem reg_discrete [DiscreteTopology X] (L : X.Line) (s : X.Raw) : L.Reg s := by
  intro x
  obtain ⟨t, ht, e⟩ := L.sheets.exists_regAt (s x)
  apply ht.congr
  simpa [nhds_discrete, Filter.EventuallyEq]

/-- Dimension over a finite scheme. Cf. also
`Transcendence.Geo.Scheme.FlatRank` (formula for morphism rank). -/
public theorem hd_discrete [Finite X] [DiscreteTopology X] (π : X ⟶ Sp k)
    [IsProjective π] (L : X.Line) :
    hd π L = ((∑ᶠ x : X, (Module.length (X.Os x) (X.Os x)).toNat : ℕ) : ℤ) := by
  let := Fintype.ofFinite X
  let (x : X) := ((Pi.evalRingHom X.Os x).comp π.spCoord).toAlgebra
  let e : S π L.toMod ≃ₗ[k] (∀ x, X.Os x) :=
    { toFun := fun (s : L.toMod.Sections) x => s x ()
      invFun := fun s => L.sectionOfReg s (reg_discrete _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := finite_S π L.fp
  have := Module.Finite.equiv e
  have (x : X) : Module.Finite k (X.Os x) :=
    Module.Finite.of_surjective _ (LinearMap.proj_surjective (R := k) (φ := X.Os) x)
  rw [hd, h0, e.finrank_eq, Module.finrank_pi_fintype, finsum_eq_sum_of_fintype]
  simp only [length_eq_local k, ENat.toNat_natCast]

omit [IsAlgClosed k] in
public theorem discrete_of_dim (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 0) :
    DiscreteTopology X ∧ Finite X := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  exact ⟨inferInstance, finite_of_compact_of_discrete⟩

variable {j : Y ⟶ X} [IsClosedImmersion j] {B : X.Line} {s : X.Raw}

omit [IsAlgClosed k] in
public theorem Cut.discrete (hc : Cut j B s) (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 1) :
    DiscreteTopology Y ∧ Finite Y := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hct := hc.toCuts.isCartier fun x =>
    isRegular_iff_mem_nonZeroDivisors.mp (hc.regular x)
  apply discrete_of_dim (j ≫ π)
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun y => WithBot.coe_le_coe.mpr
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp ?_)
  rw [zero_add, ← j.coheight_of_cartier hct]
  exact WithBot.coe_le_coe.mp ((Scheme.coheight_le_dim _).trans hdim)

/-- Order of vanishing for a nonzero regular section on an integral curve. -/
@[expose] public def vanishing (s : X.Raw) (x : X) : ℕ∞ :=
  Module.length (X.Os x) ((X.Os x) ⧸ Ideal.span {s x})

public structure FiniteZeros (s : X.Raw) : Prop where
  length (x : X) : vanishing s x < ⊤
  finite : (Function.support (vanishing s)).Finite
  closed (x : X) (hx : vanishing s x ≠ 0) : IsClosed {x}

public theorem vanishing_eq_zero (x : X) : vanishing s x = 0 ↔ IsUnit (s x) := by
  rw [vanishing, ← nonpos_iff_eq_zero, ← not_lt, Module.length_pos_iff,
    Ideal.Quotient.nontrivial_iff, not_ne_iff, Ideal.span_singleton_eq_top]

public theorem zeros_one : zeros (1 : X.Raw) = 0 := by
  have (x : X) : (vanishing 1 x).toNat = 0 := by
    rw [(vanishing_eq_zero x).mpr isUnit_one]
    rfl
  exact (finsum_congr this).trans (by simp)

theorem support_toNat :
    Function.support (fun x => (vanishing s x).toNat) ⊆ Function.support (vanishing s) :=
  fun _ hx hv => hx (congrArg ENat.toNat hv)

public theorem FiniteZeros.pos (h : FiniteZeros s) (x : X) (hx : ¬ IsUnit (s x)) :
    0 < zeros s := by
  change 0 < ∑ᶠ x, (vanishing s x).toNat
  exact finsum_pos (fun _ => Nat.zero_le _)
    ⟨x, ENat.toNat_pos (mt (vanishing_eq_zero x).mp hx) (h.length x).ne⟩
    (h.finite.subset support_toNat)

namespace Cut

variable (hc : Cut j B s)
include hc

theorem support : Function.support (vanishing s) = Set.range j := by
  ext x
  rw [Function.mem_support, ne_eq, vanishing_eq_zero, hc.unit_iff, not_not]

theorem vanishing_apply (y : Y) :
    vanishing s (j y) = Module.length (Y.Os y) (Y.Os y) := by
  rw [vanishing, ← hc.stalk]
  exact j.colength_ker y

variable (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X ≤ 1)
include π hdim

omit [IsAlgClosed k] in
public theorem finiteZeros : FiniteZeros s := by
  obtain ⟨_, _⟩ := hc.discrete π hdim
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ π)
  have mem {x : X} (hx : vanishing s x ≠ 0) : x ∈ Set.range j := by
    rw [← hc.support]
    exact hx
  constructor
  · intro x
    by_cases hx : vanishing s x = 0
    · simp [hx]
    · obtain ⟨y, rfl⟩ := mem hx
      rw [hc.vanishing_apply, Scheme.length_os_lt_top]
      exact fun _ h => (Specializes.eq h).le
  · rw [hc.support]
    exact Set.finite_range _
  · intro x hx
    obtain ⟨y, rfl⟩ := mem hx
    rw [← Set.image_singleton]
    exact (IsClosedImmersion.isClosedEmbedding j).isClosedMap _ isClosed_singleton

public theorem hd_eq_zeros (L : Y.Line) : hd (j ≫ π) L = zeros s := by
  obtain ⟨_, _⟩ := hc.discrete π hdim
  have := IsProjective.of_isClosedImmersion j
  rw [hd_discrete]
  refine congrArg Int.ofNat (Eq.symm ?_)
  change (∑ᶠ x, (vanishing s x).toNat) = _
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (Set.range j),
    finsum_mem_range (IsClosedImmersion.isClosedEmbedding j).injective]
  · exact finsum_congr fun y => congrArg ENat.toNat (hc.vanishing_apply y)
  · intro x hx
    rw [← hc.support]
    exact iff_of_true trivial (support_toNat hx)

end Cut

omit [IsAlgClosed k] in
/-- In particular each use of `zeros` in the definition of degree on an integral
projective curve is a finite sum of finite lengths. -/
public theorem finiteZeros [IsIntegral X] (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 1) (hs : B.Reg s) (h : s ≠ 0) :
    FiniteZeros s := by
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs h
  exact hc.finiteZeros π hdim

end OAI.NumberTheory.Vojta.Geometry.Numerical
