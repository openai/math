module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit.Growth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Marking
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Height
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Marking by readings

Given height data (a vector shadow, or projection of the reading,
in the harmonic space), we mark curve charts by reading at the identity.
Raw points are priced by that reading, their squared distance to a harmonic
target includes also a possible transverse discrepancy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k]

/-- Meter of a kit. -/
abbrev Kit.meter (K : Kit k) := K.s.meter k

variable [Points k]

/-- Additional data read by the pairing. -/
structure Metering (K : Kit k) where
  /-- The transverse fee. -/
  perp : K.R → ℝ
  /-- Projection in the harmonic space. -/
  vmap {B : CommAlgCat.{0} k} (ρ : B →ₐ[k] K.R) : Phi B →+ K.H

namespace Metering

variable {K L : Kit k} {n : ℕ} (m : Metering K)

/-- Laws for metering. -/
structure Valid : Prop extends K.Valid where
  regular : K.meter.Regular
  total : K.meter.Carries K.s.height
  transverse : K.meter.Carries m.perp
  perp_eq {x} : K.s.Strict x → m.perp x = K.s.height x
  vmap_sq {B : CommAlgCat k} (ρ : B →ₐ[k] K.R) (hρ : ∀ x, K.s.Strict (ρ x))
    (p : Phi B) : ‖m.vmap ρ p‖ ^ 2 ≤ (Reading.fixed ρ).q K.meter p
  vmap_comp {B C : CommAlgCat k} (ρ : B →ₐ[k] K.R) (hρ : ∀ x, K.s.Strict (ρ x))
    (f : C ⟶ B) (p : Phi C) :
    m.vmap (ρ.comp f.hom) p = m.vmap ρ (Phi.map f p)
  vmap_tr {B : CommAlgCat k} (z : K.G.Z)
    (ρ σ : B →ₐ[k] K.R) (hρ : ∀ x, K.s.Strict (ρ x))
    (h : ∀ x, σ x = K.s.tr z (ρ x)) (p : Phi B) :
    m.vmap σ p = K.H.pull z (m.vmap ρ p)

/-- Metering compatibility, for a map on wire algebras. -/
structure Compat (m' : Metering L) (f : K.R →ₐ[k] L.R)
    (i : K.H →ₗᵢ[ℂ] L.H) : Prop where
  rat {x} : K.s.rat x → L.s.rat (f x)
  unit {x} : K.s.rat x → IsUnit (f x) → IsUnit x
  height {x} : K.s.rat x → L.s.height (f x) = K.s.height x
  perp {x} : K.s.rat x → m'.perp (f x) = m.perp x
  vmap {B : CommAlgCat k} (ρ : B →ₐ[k] K.R) (hρ : ∀ x, K.s.Strict (ρ x))
    (hρ' : ∀ x, L.s.Strict (f (ρ x))) (p : Phi B) :
    m'.vmap (f.comp ρ) p = i (m.vmap ρ p)

theorem compat_id : m.Compat m (AlgHom.id _ _) (.id) where
  rat := id
  unit _ := id
  height _ := rfl
  perp _ := rfl
  vmap _ _ _ _ := rfl

section residual

variable {E : Type} [AddCommGroup E] [Module ℚ E] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (q : RatPSD E) (f : E →+ H)

open Classical in
/-- Residual Gram. -/
def discrepancy : RatPSD E :=
  letI : Module ℚ H := Module.compHom H (algebraMap ℚ ℝ)
  if h : ∀ x, ‖f x‖ ^ 2 ≤ q x then
    { bil := q.bil - (((innerₗ H).restrictScalars₁₂ ℚ ℚ).compl₁₂
        f.toRatLinearMap f.toRatLinearMap)
      comm := by
        intro x y
        change q.bil x y - ⟪f x, f y⟫ = q.bil y x - ⟪f y, f x⟫
        rw [q.comm, real_inner_comm]
      nonneg_diag := by
        intro x
        change 0 ≤ q x - ⟪f x, f x⟫
        rw [real_inner_self_eq_norm_sq, sub_nonneg]
        exact h x }
  else 0

theorem discrepancy_eq (h : ∀ x, ‖f x‖ ^ 2 ≤ q x) (x : E) :
    discrepancy q f x = q x - ‖f x‖ ^ 2 := by
  rw [discrepancy, dite_eq_left h, ← real_inner_self_eq_norm_sq]
  rfl

end residual

end Metering

namespace Kit

variable (K : Kit k) {n : ℕ} (b : Bunch K.G.Z n)

/-- Fixed reading at one pose. -/
abbrev fixed (p) := Reading.fixed (K.eval b p)

/-- Pose PSD. -/
abbrev q (p : K.Pose n) : RatPSD (Phi (K.A b)) := (K.fixed b p).q K.meter

/-- Reading across poses. -/
def reading (x : ℕ → K.Pose n) : Reading k K.R (K.A b) where
  weight i := K.weight (x i)
  eval i := K.eval b (x i)

omit [Points k] in
theorem Valid.fixed {K : Kit k} (v : K.Valid) (b : Bunch K.G.Z n) (p) :
    (K.fixed b p).OK K.meter where
  pos _ := zero_lt_one
  rat _ a := (v.strict b p a).rat
  bound a := ⟨K.s.height (K.eval b p a), fun _ => (mul_one _).symm.le⟩

omit [Points k] in
theorem Valid.reading [NeZero n] {K : Kit k} (v : K.Valid) (b : Bunch K.G.Z n) (x) :
    (K.reading b x).OK K.meter where
  pos _ := K.weight_pos _
  rat _ a := (v.strict b _ a).rat
  bound a := by
    obtain ⟨C, _, h⟩ := v.bound b a
    exact ⟨C, fun _ => h _⟩

end Kit

namespace Metering

variable {K : Kit k} {n : ℕ} (m : Metering K) (b : Bunch K.G.Z n)

/-- Pose vector map. -/
abbrev shadow (p : K.Pose n) : Phi (K.A b) →+ K.H := m.vmap (K.eval b p)

theorem Valid.shadow_sq {m : Metering K} (h : m.Valid) (b : Bunch K.G.Z n) (p x) :
    ‖m.shadow b p x‖ ^ 2 ≤ K.q b p x :=
  h.vmap_sq _ (h.strict b p) x

def Models (a : Marking K b) : Prop :=
  ∀ x v, dist (a.put x) (a.embed v) ^ 2 =
    (K.q b 1 x - ‖m.shadow b 1 x‖ ^ 2) + dist (m.shadow b 1 x) v ^ 2

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_marking : ∃ a, m.Valid → m.Models b a := by
  let r := discrepancy (K.q b 1) (m.shadow b 1)
  let a : Marking K b := {
    E := WithLp 2 (r.model.space × K.H)
    put := {
      toFun x := WithLp.toLp 2 (r.model.j x, m.shadow b 1 x)
      map_zero' := by rw [map_zero, map_zero]; rfl
      map_add' _ _ := by rw [map_add, map_add]; rfl
    }
    embed := {
      toFun v := WithLp.toLp 2 (0, v)
      map_add' _ _ := by simp [← WithLp.toLp_add]
      map_smul' c _ := by
        exact congrArg (fun z : r.model.space => WithLp.toLp 2 (z, _)) (smul_zero c).symm
      norm_map' v := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
    }
  }
  refine ⟨a, fun h x v => ?_⟩
  have hj : ‖r.model.j x‖ ^ 2 = K.q b 1 x - ‖m.shadow b 1 x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, r.model.inner_eq]
    exact discrepancy_eq _ _ (h.shadow_sq b 1) x
  rw [dist_eq_norm, dist_eq_norm]
  convert WithLp.prod_norm_sq_eq_of_L2 (α := r.model.space) (β := K.H)
    (a.put x - a.embed v) using 1
  change _ = ‖r.model.j x - 0‖ ^ 2 + ‖m.shadow b 1 x - v‖ ^ 2
  rw [sub_zero, hj]

/-- Marking by the pose PSD with harmonic projection. -/
def marking : Marking K b := (m.exists_marking b).choose

namespace Valid

variable {m : Metering K} (h : m.Valid) (b : Bunch K.G.Z n)
include h

theorem dist_sq (x v) :
    dist ((m.marking b).put x) ((m.marking b).embed v) ^ 2 =
      (K.q b 1 x - ‖m.shadow b 1 x‖ ^ 2) + dist (m.shadow b 1 x) v ^ 2 :=
  (m.exists_marking b).choose_spec h x v

theorem norm_sq (x) : ‖(m.marking b).put x‖ ^ 2 = K.q b 1 x := by
  simpa using h.dist_sq b x 0

theorem inner_scheme (x v) :
    dist ((m.marking b).put x) ((m.marking b).embed v) ^ 2 =
      K.q b 1 x + ‖v‖ ^ 2 - 2 * ⟪m.shadow b 1 x, v⟫ := by
  rw [h.dist_sq, dist_eq_norm, norm_sub_sq_real]
  ring

end Valid
end Metering

namespace Shift

variable {K L : Kit k} {n n' : ℕ} {b : Bunch K.G.Z n} {c : Bunch L.G.Z n'}

abbrev Metered (r : Shift K L b c) (m : Metering K) (m' : Metering L) : Prop :=
  m.Compat m' r.wire r.includeH

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
