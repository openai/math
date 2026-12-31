module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Lift
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.URep.UnitBasis
import OAI.NumberTheory.Langlands.UOpsBasic
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.Unitary

/-!
# Centralizing an inner product

We average a unitary coefficient over conjugacy, purely algebraically
using a Reynolds operator. Orthogonal decomposition and Schur's lemma give
a sum of characters with nonnegative coefficients.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open FRep
open scoped InnerProductSpace

variable {G : Type} [Group G] {X Y : FRep ℂ G}

namespace Average

def op (c : G →₀ ℂ) (g : G) (X : FRep ℂ G) : Module.End ℂ X :=
  ∑ a ∈ c.support, c a • X.ρ (a * g * a⁻¹)

def Works (c : G →₀ ℂ) (g : G) (X : FRep ℂ G) : Prop :=
  ∑ a ∈ c.support, c a = 1 ∧ ∀ b, Commute (op c g X) (X.ρ b)

lemma reynolds (hs : X.Semisimple) (g : G) : ∃ c, Works c g X := by
  let D : FRep ℂ G := 1
  let Y := X.linHom X
  have hy : Y.Semisimple :=
    (X.dual_tensor_hom X).semisimple.mp (hs.dual.tensor hs)
  let Z := D.prod Y
  let z : Z := ((1 : ℂ), X.ρ g)
  let v (a : G) := Z.ρ a z
  let S : Z.Subrep := ⟨Submodule.span ℂ (Set.range v), by
    intro a x hx
    induction hx using Submodule.span_induction with
    | mem y h =>
      obtain ⟨b, rfl⟩ := h
      exact Submodule.subset_span ⟨a * b, by simp [v, Module.End.mul_apply]⟩
    | zero => simp
    | add _ _ _ _ ih ih' => rw [map_add]; exact Submodule.add_mem _ ih ih'
    | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih⟩
  let p : (Z.sub S).Hom D := (fst D Y).comp (Z.subtype S)
  have hz : Z.Semisimple := semisimple_one.prod hy

  have hp : Function.Surjective p := by
    intro t
    have hz : z ∈ S.toSubmodule := Submodule.subset_span ⟨1, by simp [v]⟩
    exact ⟨(show ℂ from t) • (⟨z, hz⟩ : Z.sub S), mul_one (show ℂ from t)⟩
  obtain ⟨q, hq⟩ := (hz.sub S).exists_rightInverse p hp
  let w := q (1 : ℂ)
  have hw : (w.val : Z) ∈ Submodule.span ℂ (Set.range v) := w.prop
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  have vw (a) : v a = ((1 : ℂ), X.ρ (a * g * a⁻¹)) := by
    refine Prod.ext rfl ?_
    rw [map_mul, map_mul]
    rfl
  change ∑ a ∈ c.support, c a • v a = (w.val : D × Y) at hc
  simp only [vw] at hc
  refine ⟨c, ?_, fun b => ?_⟩
  · have h0 := congrArg (LinearMap.fst ℂ D Y) hc
    rw [map_sum] at h0
    have h : (∑ a ∈ c.support, c a • (1 : ℂ)) = 1 :=
      h0.trans (hq _)
    simpa using h
  · have hw' : w = (Z.sub S).ρ b w := q.comm b (1 : ℂ)
    have h : op c g X = w.val.2 := by
      have h0 := congrArg (LinearMap.snd ℂ D Y) hc
      rw [map_sum] at h0
      exact h0
    rw [h]
    have h' : w.val.2 = X.ρ b * w.val.2 * X.ρ b⁻¹ :=
      congrArg (fun u : Z.sub S => u.val.2) hw'
    unfold Commute SemiconjBy
    exact (congrArg (· * X.ρ b) h').trans (by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one])

variable {c : G →₀ ℂ} {g : G}

lemma op_hom (i : Y.Hom X) (y : Y) :
    i (op c g Y y) = op c g X (i y) := by
  simp [op, LinearMap.sum_apply, i.comm]

lemma Works.sub (h : Works c g X) (S : X.Subrep) : Works c g (X.sub S) := by
  refine ⟨h.1, fun b => LinearMap.ext fun y => X.subtype_injective S ?_⟩
  rw [Module.End.mul_apply, Module.End.mul_apply, op_hom, (X.subtype S).comm, (X.subtype S).comm, op_hom]
  exact LinearMap.congr_fun (h.2 b) _

lemma Works.trace (h : Works c g X) :
    LinearMap.trace ℂ _ (op c g X) = X.char g := by
  simp only [op, map_sum, map_smul]
  change ∑ a ∈ c.support, c a * X.char (a * g * a⁻¹) = _
  simp_rw [char_conj]
  rw [← Finset.sum_mul, h.1, one_mul]

variable [TopologicalSpace G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure Model (X : FRep ℂ G) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  e : X →ₗ[ℂ] V
  injective : Function.Injective e
  cont (x : X) : Continuous (fun a ↦ e (X.ρ a x))
  inner (a : G) (x y : X) : ⟪e (X.ρ a x), e (X.ρ a y)⟫_ℂ = ⟪e x, e y⟫_ℂ

variable (i : Model X V)

def Model.sub (S : X.Subrep) : Model (X.sub S) V where
  e := i.e.comp (X.subtype S).toLinearMap
  injective := i.injective.comp (X.subtype_injective S)
  cont x := i.cont x.val
  inner a x y := i.inner a x.val y.val

include i in
lemma unitary : X.UNITARY := by
  let := NormedAddCommGroup.induced _ _ i.e i.injective
  let := InnerProductSpace.induced i.e
  have hc (x : X) : Continuous fun a => X.ρ a x :=
    continuous_induced_rng.mpr (i.cont x)
  have hn a (x : X) : ‖X.ρ a x‖ = ‖x‖ := by
    change ‖i.e (X.ρ a x)‖ = ‖i.e x‖
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, i.inner]
  obtain ⟨R, f, hf⟩ := URep.exists_isometry X.ρ hc hn
  exact ⟨R, ⟨.mk f.toLinearEquiv fun a => LinearMap.ext (hf a)⟩⟩

def Centralizable (i : Model X V) : Prop :=
  ∀ x : X, ∃ f : Formal G, (∀ d, 0 ≤ f d) ∧
    ∀ (c : G →₀ ℂ) g, Works c g X → value f g = ⟪i.e x, i.e (op c g X x)⟫_ℂ

lemma base (hs : X.Simple) : Centralizable i := by
  classical
  intro x
  let d : UDual G := ⟨X.ucl (unitary i), (X.simple_ucl _).mpr hs⟩
  have nd : (X.dim : ℂ) ≠ 0 := by exact_mod_cast hs.dim_pos.ne'
  refine ⟨Finsupp.single d (‖i.e x‖^2 / X.dim), fun r => ?_, fun c g h => ?_⟩
  · rw [Finsupp.single_apply]
    split <;> positivity
  · obtain ⟨a, ha⟩ := hs.exists_smul_of_commutes _ h.2
    rw [value_single]
    change _ * (X.ucl (unitary i)).char g = _
    rw [char_ucl, ← h.trace, ha, map_smul, LinearMap.trace_id,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change _ * (a * (X.dim : ℂ)) = _
    push_cast
    field_simp
    exact mul_comm _ _

lemma split (S T : X.Subrep) (hst : IsCompl S.toSubmodule T.toSubmodule)
    (ortho : ∀ x ∈ S.toSubmodule, ∀ y ∈ T.toSubmodule, ⟪i.e x, i.e y⟫_ℂ = 0)
    (hs : Centralizable (i.sub S)) (ht : Centralizable (i.sub T)) :
    Centralizable i := by
  intro z
  have hz : z ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [hst.sup_eq_top]; trivial

  obtain ⟨x', hx, y', hy, rfl⟩ := Submodule.mem_sup.mp hz
  let x : X.sub S := ⟨x', hx⟩
  let y : X.sub T := ⟨y', hy⟩
  obtain ⟨f, hf, hf'⟩ := hs x
  obtain ⟨f', hg, hg'⟩ := ht y
  refine ⟨f + f', fun d => add_nonneg (hf d) (hg d), fun c g h => ?_⟩
  rw [value_add, hf' _ _ (h.sub S), hg' _ _ (h.sub T)]
  change _ = ⟪i.e (X.subtype S x + X.subtype T y),
    i.e (op c g X (X.subtype S x + X.subtype T y))⟫_ℂ
  rw [map_add, map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
    ← op_hom, ← op_hom]
  let u := op c g (X.sub S) x
  let v := op c g (X.sub T) y
  have e : ⟪i.e (X.subtype S x), i.e (X.subtype T v)⟫_ℂ = 0 :=
    ortho x.val x.prop v.val v.prop
  have e' : ⟪i.e (X.subtype T y), i.e (X.subtype S u)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mpr (ortho u.val u.prop y.val y.prop)
  rw [e, e', add_zero, zero_add]
  rfl

lemma all (X : FRep ℂ G) : ∀ i : Model X V, Centralizable i := by
  refine dim_induction (P := fun X => ∀ i : Model X V, Centralizable i) X ?_
  intro X ih i
  rcases Nat.eq_zero_or_pos X.dim with hz | hp
  · have := (dim_eq_zero_iff X).mp hz
    intro x
    exact ⟨0, fun _ => le_rfl, fun c g _ => by simp [Subsingleton.elim x 0]⟩
  by_cases hs : X.Simple
  · exact base i hs
  rw [simple_iff, and_iff_right hp] at hs
  push Not at hs
  obtain ⟨S, hb, ht⟩ := hs
  let := NormedAddCommGroup.induced _ _ i.e i.injective
  let := InnerProductSpace.induced i.e
  let T : X.Subrep := ⟨S.toSubmoduleᗮ, by
    intro a y hy x hx
    change ⟪i.e x, i.e (X.ρ a y)⟫_ℂ = 0
    rw [← i.inner a⁻¹, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    exact hy _ (S.apply_mem_toSubmodule _ hx)⟩
  have hst : IsCompl S.toSubmodule T.toSubmodule := S.toSubmodule.isCompl_orthogonal
  have hn : T ≠ ⊤ := by
    intro he
    apply hb
    apply Subrepresentation.toSubmodule_injective
    have hi := hst.inf_eq_bot
    rw [he] at hi
    simpa using hi
  exact split i S T hst (fun x hx _ hy => hy _ hx)
    (ih _ (X.dim_sub_lt ht) _) (ih _ (X.dim_sub_lt hn) _)

public theorem coefficient [FiniteDimensional ℂ V]
    (γ : G →* (V ≃ₗᵢ[ℂ] V))
    (hc : ∀ x, Continuous (fun g => γ g x)) (x : V) :
    ∃ f : Formal G, (∀ d, 0 ≤ f d) ∧
      ∀ (g : G) (z : ℂ), (∀ a, ⟪x, γ (a * g * a⁻¹) x⟫_ℂ = z) → value f g = z := by
  let r : G →* Module.End ℂ V :=
    { toFun := fun g => (γ g).toLinearEquiv.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro a b; rw [map_mul]; rfl }
  let X := FRep.of r
  let i : Model X V :=
    { e := LinearMap.id
      injective := fun _ _ h => h
      cont := hc
      inner := fun a x y => (γ a).inner_map_map x y }
  obtain ⟨f, hf, hf'⟩ := all X i x
  refine ⟨f, hf, fun g z h => ?_⟩
  obtain ⟨c, hc⟩ := reynolds (unitary i).semisimple g
  rw [hf' _ _ hc]
  simp only [op, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, inner_sum,
    inner_smul_right]
  change ∑ a ∈ c.support, c a * ⟪x, γ (a * g * a⁻¹) x⟫_ℂ = _
  simp_rw [h]
  rw [← Finset.sum_mul, hc.1, one_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Average
