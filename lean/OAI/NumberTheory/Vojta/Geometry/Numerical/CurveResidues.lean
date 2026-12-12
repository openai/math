module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.ResidueTheorem
public import OAI.NumberTheory.Vojta.Geometry.Numerical.ZeroDivisorDegree
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Geometry.Numerical.StalkwiseGluing
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Vojta.Noetherian

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open LineBundle Numerical
open scoped ENat

structure Curve (k : Type) [Field k] where
  C : Scheme.{0}
  [integral : IsIntegral C]
  π : C ⟶ Sp k
  [projective : IsProjective π]
  dim : topologicalKrullDim C = 1

namespace Curve

attribute [instance] integral projective

variable {k : Type} [Field k] (X : Curve k)

scoped instance : Algebra k X.C.Fn := X.π.spFn.toAlgebra
scoped instance (x : X.C) : Algebra k (X.C.Os x) := (X.π.spOs x).toAlgebra

local instance : IsProper X.π := IsProjective.isProper _
local instance : AlgebraicGeometry.IsNoetherian X.C := isNoetherian_of_finiteType X.π

theorem height {x : X.C} (hx : x ≠ genericPoint X.C) : Order.height x = 0 := by
  have h : x < genericPoint X.C := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes x, fun e => hx
      (Specializes.antisymm e (genericPoint_specializes x)).eq⟩
  have h' := Order.height_strictMono h (X.π.height_lt_top _)
  have l : Order.height (genericPoint X.C) ≤ 1 :=
    WithBot.coe_le_coe.mp ((Scheme.height_le_dim _).trans_eq X.dim)
  simpa using h'.trans_le l

theorem closed {x : X.C} (hx : x ≠ genericPoint X.C) : IsClosed {x} := by
  have h := Order.height_eq_zero.mp (X.height hx)
  refine isClosed_of_closure_subset fun y hy => ?_
  have : y ≤ x := specializes_iff_mem_closure.mpr hy
  exact (Specializes.antisymm this (h this)).eq.symm

theorem nhds_generic : cofinite ≤ 𝓝 (genericPoint X.C) := by
  intro s hs
  obtain ⟨u, sub, op, hu⟩ := mem_nhds_iff.mp hs
  apply mem_of_superset _ sub
  obtain ⟨S, fin, cl, irr, eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible op.isClosed_compl
  change uᶜ.Finite
  rw [eq]
  refine fin.sUnion fun t ht => ?_
  have g := (irr t ht).isGenericPoint_genericPoint (cl t ht)
  rw [← g.def, (X.closed _).closure_eq]
  · exact Set.finite_singleton _
  · intro e
    exact (show genericPoint X.C ∈ uᶜ from by rw [eq, ← e]; exact ⟨t, ht, g.mem⟩) hu

theorem near (P : X.C → Prop) (h : ∀ᶠ y in cofinite, P y)
    (hη : P (genericPoint X.C)) (x : X.C) :
    ∀ᶠ y in 𝓝 x, x ≠ y → P y := by
  have hf : {y | ¬ (x ≠ y → P y)}.Finite :=
    h.mono fun y hy _ => hy
  have hc : IsClosed {y | ¬ (x ≠ y → P y)} := by
    simpa only [Set.biUnion_of_singleton] using hf.isClosed_biUnion
      (fun y hy => X.closed (x := y) (by rintro rfl; exact hy fun _ => hη))
  exact mem_of_superset (hc.isOpen_compl.mem_nhds (by simp)) fun _ h => not_not.mp h

variable [IsAlgClosed k]
open IsLocalRing

private theorem length_eq (x : X.C) (s : X.C.Os x) (hs : s ≠ 0) :
    Module.length k (X.C.Os x ⧸ Ideal.span {s}) =
      Module.length (X.C.Os x) (X.C.Os x ⧸ Ideal.span {s}) := by
  rw [length_restrictScalars k (X.C.Os x)]
  by_cases hx : x = genericPoint X.C
  · subst x
    have h : IsUnit s := show @IsUnit X.C.Fn _ s from isUnit_iff_ne_zero.mpr hs
    rw [Ideal.span_singleton_eq_top.mpr h, Module.length_eq_zero, zero_mul]
  let R := ResidueField (X.C.Os x)
  have hh := X.height hx
  rw [X.π.height_eq_trdeg, Scheme.ptRes_def, Scheme.pt.pt_map,
    X.π.pt_ptOs_sp, Sp.toRingHom_map, Sp.toRingHom_pt] at hh
  change (algebraMap k R).trdegENat = 0 at hh
  rw [RingHom.trdegENat_algebraMap, Cardinal.toENat_eq_zero] at hh
  have : Algebra.IsAlgebraic k R := trdeg_eq_zero_iff.mp hh
  have surj : Function.Surjective (algebraMap k R) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have eq : Module.length (ResidueField k) R = 1 :=
    (Module.length_eq_of_surjective (residue_surjective (R := k))).symm.trans
      ((Module.length_eq_of_surjective surj).trans (Module.length_eq_one _ _))
  rw [eq, mul_one]

theorem fin (x : X.C) (s : X.C.Os x) (hs : s ≠ 0) :
    FiniteDimensional k (X.C.Os x ⧸ Ideal.span {s}) := by
  have : Ring.KrullDimLE 1 (X.C.Os x) := by
    rw [Ring.krullDimLE_iff, Nat.cast_one]
    exact ((ringKrullDim_stalk_eq_coheight x).le.trans
      (Scheme.coheight_le_dim x)).trans_eq X.dim
  have h : IsFiniteLength k (X.C.Os x ⧸ Ideal.span {s}) := by
    rw [← Module.length_ne_top_iff, X.length_eq x s hs, Module.length_ne_top_iff]
    exact isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero hs)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1
  infer_instance

def loc (x : X.C) : Local k X.C.Fn where
  R := X.C.Os x
  j := { X.C.toFn x with commutes' := X.π.toFn_spOs x }
  inj := X.C.toFn_injective x
  den a := by
    obtain ⟨⟨t, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (X.C.Os x)) a
    refine ⟨s, nonZeroDivisors.ne_zero s.property, t, ?_⟩
    rw [mul_comm]; exact e.symm
  fin := X.fin x

private theorem reg (x : X.C) (a : X.C.Fn) :
    (1 : X.C.Line).Regular x a ↔ a ∈ Set.range (X.loc x).j :=
  regular_one

theorem cof (a : X.C.Fn) :
    ∀ᶠ x in cofinite, a ∈ Set.range (X.loc x).j :=
  X.nhds_generic ((regular_genericPoint 1 a).eventually.mono fun x hx => (X.reg x a).mp hx)

/-- Diagonal map to direct sum of spaces of principal parts. -/
def diag := pp X.loc X.cof

local notation "O" => (1 : X.C.Line)

theorem ker : FiniteDimensional k (LinearMap.ker X.diag) := by
  let g : S X.π (O).toMod →ₗ[k] X.C.Fn := {
    toFun := fun (s : (O).toMod.Sections) => s _ ()
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  have := finite_S X.π (O).fp
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range g) ?_
  intro a ha
  obtain ⟨s, hs, e⟩ : ∃ s, (O).Reg s ∧ X.C.atGen s = a := by
    rw [← regular_everywhere_iff]
    intro x
    rw [X.reg, ← Local.q_zero]
    change proj X.loc x (X.diag a) = _
    rw [LinearMap.mem_ker.mp ha, map_zero]
  exact ⟨(O).sectionOfReg s hs, e⟩

private def val (p : Parts X.loc) (x : X.C) : X.C.Raw :=
  (O).extendFn ((X.loc x).lift (proj X.loc x p))

private theorem val_coh (p : Parts X.loc) (x : X.C) :
    ∀ᶠ y in 𝓝 x, (O).RegAt y (X.val p x - X.val p y) := by
  let a y := (X.loc y).lift (proj X.loc y p)
  have h : ∀ᶠ y in cofinite, (O).Regular y (a x) ∧ (O).Regular y (a y) := by
    filter_upwards [X.cof (a x), proj_finite _ p] with y h e
    rw [X.reg, X.reg]
    refine ⟨h, 0, ?_⟩
    dsimp [a]; rw [e, map_zero, map_zero]
  filter_upwards [X.near _ h ⟨regular_genericPoint .., regular_genericPoint ..⟩ x] with y hy
  by_cases e : x = y
  · rw [e, sub_self]; exact (O).regAt_zero _
  · exact (hy e).1.regAt_extendFn.sub (hy e).2.regAt_extendFn

theorem coker : FiniteDimensional k (Parts X.loc ⧸ LinearMap.range X.diag) := by
  let W := LinearMap.range X.diag
  let I := Module.Free.ChooseBasisIndex k (Parts X.loc ⧸ W)
  let b : Module.Basis I k _ := Module.Free.chooseBasis k (Parts X.loc ⧸ W)
  choose p hp using fun i => W.mkQ_surjective (b i)
  suffices Finite I from Module.Finite.of_basis b
  refine finite_of_independent (O).toMod X.π.spSections
    (by let := (O).toMod.scalar X.π.spSections; exact (QC.finite_projective X.π (O).fp).finite 1)
    (fun i => X.val (p i)) (fun i => X.val_coh (p i)) ?_
  intro t c w hw
  refine linearIndependent_iff'.mp b.linearIndependent t c ?_
  have he : ∑ i ∈ t, c i • p i ∈ W := by
    refine ⟨X.C.atGen w, ?_⟩
    symm; apply parts_ext; intro x
    have h : (O).RegAt x
        ((∑ i ∈ t, X.π.spCoord (c i) * X.val (p i) x) - (show X.C.Raw from w)) := hw x
    have z := h.regular
    rw [X.reg, ← Local.q_zero, map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at z
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
    rw [map_smul, map_mul, val, atGen_extendFn]
    change _ = (X.loc x).q (c i • _)
    rw [map_smul, Local.lift_spec]
  simpa only [map_sum, map_smul, hp] using
    (show W.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero W).mpr he)

abbrev Forms := Ω[X.C.Fn⁄k]

def res (x : X.C) : X.Forms →ₗ[k] k := (X.loc x).res

theorem residue (ω : X.Forms) :
    ∀ᶠ s : Finset X.C in atTop, ∑ x ∈ s, X.res x ω = 0 := by
  have : FiniteDimensional k (LinearMap.ker (pp X.loc X.cof)) := X.ker
  have : FiniteDimensional k (Parts X.loc ⧸ LinearMap.range (pp X.loc X.cof)) := X.coker
  exact residue_theorem X.loc X.cof ω

def dlog (a : X.C.Fn) : X.Forms := a⁻¹ • KaehlerDifferential.D k X.C.Fn a

omit [IsAlgClosed k] in
theorem dlog_mul {a b : X.C.Fn} (ha : a ≠ 0) (hb : b ≠ 0) :
    X.dlog (a*b) = X.dlog a + X.dlog b := by
  unfold dlog
  rw [Derivation.leibniz, smul_add, ← mul_smul, ← mul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ ha, mul_comm b⁻¹, inv_mul_cancel_right₀ hb, add_comm]

/-- Local contribution for a formula for the degree. It uses the raw
bundle presentation (via the coefficient relating generic and local
frames); the change vs computing with a section comes from residues
of a global rational differential and adds up to zero. -/
def weight (L : X.C.Line) (x : X.C) : k :=
  X.res x (X.dlog (L.coeff x))

theorem weight_reg {L : X.C.Line} {x : X.C} {s : X.C.Raw}
    (hs : L.RegAt x s) (hx : s x ≠ 0) :
    X.weight L x + X.res x (X.dlog (X.C.atGen s)) = (vanishing s x).toNat := by
  have hn := (map_ne_zero_iff _ (X.C.toFn_injective x)).mpr hx
  rw [hs.toFn] at hn
  have := X.fin x _ hx
  rw [weight, ← map_add,
    ← X.dlog_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    ← hs.toFn, vanishing, ← X.length_eq x _ hx, Module.length_eq_finrank,
    ENat.toNat_natCast]
  exact (X.loc x).res_dlog _ hx

theorem weight_frame {L : X.C.Line} {x : X.C} {s : X.C.Raw}
    (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    X.res x (X.dlog (X.C.atGen s)) = - X.weight L x := by
  rw [eq_neg_iff_add_eq_zero, add_comm, X.weight_reg hs hu.ne_zero,
    (vanishing_eq_zero x).mpr hu, ENat.toNat_zero, Nat.cast_zero]

private theorem weight_eff {L : X.C.Line} {s : X.C.Raw}
    (hs : L.Reg s) (hn : ∀ x, s x ≠ 0) :
    ∀ᶠ t : Finset X.C in atTop, ∑ x ∈ t, X.weight L x = zeros s := by
  have f := (finiteZeros X.π X.dim.le hs (by
    rintro rfl
    exact hn (genericPoint X.C) rfl)).finite
  filter_upwards [eventually_ge_atTop f.toFinset, X.residue (X.dlog (X.C.atGen s))]
    with t ht e
  rw [zeros, finsum_eq_sum_of_support_subset _ (s := t), Nat.cast_sum,
    ← add_zero (∑ x ∈ t, X.weight L x), ← e, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun x _ => X.weight_reg (hs x) (hn x)
  · intro x hx
    apply ht
    refine f.mem_toFinset.mpr fun e => hx ?_
    change (vanishing s x).toNat = 0
    rw [e]; rfl

theorem weight_degree (L : X.C.Line) {d : ℤ} (hd : IsDegree L d) :
    ∀ᶠ t : Finset X.C in atTop, ∑ x ∈ t, X.weight L x = d := by
  obtain ⟨M, s, v, hs, hns, hv, hnv, rfl⟩ := hd
  filter_upwards [X.weight_eff hs hns, X.weight_eff hv hnv] with t es ev
  push_cast
  rw [← es, ← ev, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weight, weight, weight, coeff_mul,
    X.dlog_mul (coeff_ne_zero L x) (coeff_ne_zero M x), map_add]

end Curve

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
