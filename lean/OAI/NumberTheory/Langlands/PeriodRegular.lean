module

public import OAI.NumberTheory.Langlands.FRep.Admissible
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Projection for semilinear representations

Elementary comparison argument by a shortest relation. The typical case has
one weight and a group of automorphisms of a domain whose fixed ring even
in the fraction field is K. Allowing distinct weights is useful when
discussing Hodge–Tate periods.

In particular, any K-linear coefficient function on the period ring can
be realized on the module (on semiperiods times scalars). These coefficient
operators will let us descend linear relations without choosing bases of
all the period spaces in applications.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.PeriodAux

open Module

variable {K A M G W : Type}
  [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
  [Module A M] [IsScalarTower K A M]
  (σ : G → A → A) (T : G → M →ₗ[K] M) (w : W → G → A)

variable
  (hT : ∀ g a x, T g (a • x) = σ g a • T g x)
  (htors : ∀ (a : A) (x : M), a ≠ 0 → a • x = 0 → x = 0)
  (hsep : ∀ (i j : W) (a b : A), a ≠ 0 → b ≠ 0 →
    (∀ g, b * (σ g a * w i g) = (σ g b * w j g) * a) →
    i = j ∧ ∃ c : K, a = c • b)

include hT htors hsep in
/-- Independence of semiperiods extends from K to A and across weights. -/
public theorem semiperiod_independent {ι : Type} (v : ι → M) (d : ι → W)
    (hv : ∀ i g, T g (v i) = w (d i) g • v i)
    (hli : ∀ t, LinearIndepOn K v {i | d i = t}) :
    LinearIndependent A v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    -- A relation vanishing at one position vanishes everywhere.
    have vanish (f : ι → A) (hf : ∑ i ∈ s, f i • v i = 0) {j} (hj : j ∈ s) (hz : f j = 0) :
        ∀ i ∈ s, f i = 0 := by
      intro i hi
      by_cases he : i = j
      · exact he.symm ▸ hz
      rw [← Finset.add_sum_erase _ _ hj, hz, zero_smul, zero_add] at hf
      exact ih _ (Finset.erase_ssubset hj) f hf i (Finset.mem_erase.mpr ⟨he, hi⟩)
    intro f hf j hj
    by_contra hne
    -- Hence any relation is proportional to its transform.
    have same (i) (hi : i ∈ s) :
        d i = d j ∧ ∃ c : K, f i = c • f j := by
      apply hsep _ _ _ _ (fun hz => hne (vanish _ hf hi hz j hj)) hne
      intro g
      let u (k : ι) := σ g (f k) * w (d k) g
      have hu : ∑ k ∈ s, u k • v k = 0 := by
        have := congrArg (T g) hf
        simp only [map_sum, hT, hv, ← mul_smul, map_zero] at this
        exact this
      apply sub_eq_zero.mp
      refine vanish (fun k => f j * u k - u j * f k) ?_ hj
        (sub_eq_zero.mpr (mul_comm _ _)) i hi
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hu, hf, smul_zero, sub_self]
    -- Descend the relation to a single weight.
    choose! c hc using fun i hi => (same i hi).2
    have hrel : ∑ i ∈ s, c i • v i = 0 := by
      apply htors (f j) _ hne
      rw [Finset.smul_sum]
      refine (Finset.sum_congr rfl ?_).trans hf
      intro i hi
      rw [smul_comm, ← smul_assoc, ← hc i hi]
    have := linearIndepOn_iff'.mp (hli (d j)) s c (fun i hi => (same i hi).1) hrel j hj
    exact hne ((hc j hj).trans (by rw [this, zero_smul]))

private theorem extend_operator {ι : Type} (v : ι → M) (hv : LinearIndependent A v)
    (D : ι → A →ₗ[K] M) :
    ∃ P : M →ₗ[K] M, ∀ i a, P (a • v i) = D i a := by
  let S := Submodule.span A (Set.range v)
  let F : S.restrictScalars K →ₗ[K] M :=
    (Finsupp.lsum K D).comp (hv.repr.restrictScalars K)
  obtain ⟨P, hP⟩ := F.exists_extend
  refine ⟨P, fun i a => ?_⟩
  let x : S := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  calc
    P (a • v i) = Finsupp.lsum K D (hv.repr (a • x)) :=
      LinearMap.congr_fun hP (a • x : S)
    _ = D i a := by
      rw [map_smul, hv.repr_eq_single i x rfl, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.lsum_single]

include hT htors hsep in
/-- Weight-dependent coefficient operators. -/
public theorem semiperiod_operator (L : W → A →ₗ[K] K) :
    ∃ P : M →ₗ[K] M, ∀ (i : W) (v : M), (∀ g, T g v = w i g • v) →
      ∀ a, P (a • v) = L i a • v := by
  let S (i : W) : Submodule K M := {
    carrier := {x | ∀ g, T g x = w i g • x}
    zero_mem' g := by rw [map_zero, smul_zero]
    add_mem' hx hy g := by rw [map_add, smul_add, hx, hy]
    smul_mem' c x hx g := by rw [map_smul, hx, smul_comm]
  }
  let ι (i : W) := Free.ChooseBasisIndex K (S i)
  let b (i : W) : Basis (ι i) K (S i) := Free.chooseBasis ..
  let v (i : Sigma ι) : M := b i.1 i.2
  have hv : LinearIndependent A v := by
    refine semiperiod_independent σ T w hT htors hsep v Sigma.fst
      (fun i => (b i.1 i.2).prop) (fun i => ?_)
    have h : {j : Sigma ι | j.1 = i} = Set.range (Sigma.mk i) := by
      ext ⟨j, k⟩
      constructor
      · rintro (rfl : j = i)
        exact ⟨k, rfl⟩
      · rintro ⟨k, he⟩
        exact congrArg Sigma.fst he.symm
    have hi : Function.Injective (Sigma.mk i : ι i → Sigma ι) :=
      fun _ _ e => by cases e; rfl
    rw [h, linearIndepOn_range_iff hi]
    exact (b i).linearIndependent.map' (S i).subtype (S i).ker_subtype
  obtain ⟨P, hP⟩ := extend_operator v hv fun i => (L i.1).smulRight (v i)
  refine ⟨P, fun i x hx a => ?_⟩
  have h : P.comp ((DistribSMul.toLinearMap K M a).comp (S i).subtype)
      = L i a • (S i).subtype :=
    (b i).ext fun j => hP ⟨i, j⟩ a
  exact LinearMap.congr_fun h (⟨x, hx⟩ : S i)

end OAI.NumberTheory.Langlands.PeriodAux

/-! ## Regular actions on period rings -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

variable {k E G A K : Type} [Field k] [Field E] [Algebra k E]
  [Group G] [CommRing A] [Algebra k A] [Field K]

/-- An action compatible with multiplication. -/
structure PeriodAction (σ : Representation k G A) : Prop where
  one : ∀ g, σ g 1 = 1
  mul : ∀ g x y, σ g (x * y) = σ g x * σ g y

/-- Regularity criterion on a ring action with field of constants K:
every invariant fraction belongs to K. -/
structure RegularAction (σ : Representation k G A)
    [Algebra k K] (ι : K →ₐ[k] A) : Prop extends PeriodAction σ where
  domain : IsDomain A
  fixed : ∀ c g, σ g (ι c) = ι c
  frac : ∀ (a b : A), b ≠ 0 → (∀ g, b * σ g a = σ g b * a) →
    ∃ c, a = ι c * b

variable {σ : Representation k G A}

theorem RegularAction.const [Algebra k K] {ι : K →ₐ[k] A} (h : RegularAction σ ι)
    {x : A} (hx : ∀ g, σ g x = x) : x ∈ ι.range := by
  have := h.domain
  obtain ⟨c, hc⟩ := h.frac x 1 one_ne_zero (by intro g; rw [hx, h.one])
  rw [hc, mul_one]
  exact ⟨_, rfl⟩

namespace PeriodAction

variable (h : PeriodAction σ) (X : FRep E G)

/-- Action of one element. -/
def alg (g : G) : A →ₐ[k] A :=
  AlgHom.ofLinearMap (σ g) (h.one g) (h.mul g)

@[simp] theorem alg_apply (g : G) (a : A) : h.alg g a = σ g a := rfl

include h in
theorem diag_rmul (g : G) (a : A) (x : PT k E X A) :
    X.diag σ g (PT.rmul k E X a x) = PT.rmul k E X (σ g a) (X.diag σ g x) :=
  PT.map_rmul (X.ρ g) (h.alg g) a x

theorem diag_smul (g : G) (r : E ⊗[k] A) (x : PT k E X A) :
    X.diag σ g (r • x) =
      Algebra.TensorProduct.map (AlgHom.id E E) (h.alg g) r • X.diag σ g x :=
  PT.map_smul_alg (X.ρ g) (h.alg g) r x

include h in
theorem rmul_mem_periods {a : A} (ha : ∀ g, σ g a = a)
    {x : PT k E X A} (hx : x ∈ X.periods σ) :
    PT.rmul k E X a x ∈ X.periods σ := by
  intro g
  rw [h.diag_rmul, hx g, ha]

end PeriodAction

namespace PT

variable (k E) (X : Type) [AddCommGroup X] [Module E X]

/-- The right A-action; not an instance. -/
abbrev rightModule (A : Type) [CommRing A] [Algebra k A] : Module A (PT k E X A) where
  smul := fun a => rmul k E X a
  one_smul x := LinearMap.congr_fun rmul_one x
  mul_smul a b x := LinearMap.congr_fun (rmul_mul a b) x
  smul_zero a := map_zero (rmul k E X a)
  smul_add a x y := map_add (rmul k E X a) x y
  add_smul a b x := LinearMap.congr_fun (rmul_add a b) x
  zero_smul x := LinearMap.congr_fun rmul_zero x

variable {k E X}

theorem rmul_injective [IsDomain A] {a : A} (ha : a ≠ 0) :
    Function.Injective (rmul k E X a) :=
  map_injective (f := LinearMap.id) (g := LinearMap.mul k A a)
    Function.injective_id (fun _ _ => mul_left_cancel₀ ha)

end PT

namespace FRep

variable (X : FRep E G)

/-- Weight-dependent coefficient operators on the period tensor. -/
theorem exists_semi_operator (h : PeriodAction σ) [IsDomain A]
    [Algebra K A] (hfix : ∀ c g, σ g (algebraMap K A c) = algebraMap K A c)
    {W : Type} (w : W → G → A)
    (hsep : ∀ (i j : W) (a b : A), a ≠ 0 → b ≠ 0 →
      (∀ g, b * (σ g a * w i g) = (σ g b * w j g) * a) →
      i = j ∧ ∃ c : K, a = c • b)
    (L : W → A →ₗ[K] K) :
    ∃ P : PT k E X A →+ PT k E X A,
      ∀ i x, (∀ g, X.diag σ g x = PT.rmul k E X (w i g) x) →
      ∀ a, P (PT.rmul k E X a x) = PT.rmul k E X (algebraMap K A (L i a)) x := by
  let := PT.rightModule k E X A
  let := Module.compHom (PT k E X A) (algebraMap K A)
  have : IsScalarTower K A (PT k E X A) :=
    ⟨fun c a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let T (g : G) : PT k E X A →ₗ[K] PT k E X A := {
    toFun := X.diag σ g
    map_add' := map_add _
    map_smul' := fun c x => by
      change X.diag σ g (PT.rmul k E X (algebraMap K A c) x) = _
      rw [h.diag_rmul, hfix]
      rfl
  }
  have ht (a : A) (x : PT k E X A) (ha : a ≠ 0) (hx : a • x = 0) : x = 0 :=
    PT.rmul_injective ha (hx.trans (map_zero (PT.rmul k E X a)).symm)
  obtain ⟨P, hP⟩ := PeriodAux.semiperiod_operator (fun g => σ g) T w
    (fun g a x => h.diag_rmul X g a x) ht hsep L
  exact ⟨P.toAddMonoidHom, hP⟩

end FRep

namespace RegularAction

variable [Algebra k K] [Algebra K A] [IsScalarTower k K A]
variable (h : RegularAction σ (IsScalarTower.toAlgHom k K A))
  (X : FRep E G) (L : A →ₗ[K] K)

include h in
private theorem exists_operator :
    ∃ P : PT k E X A →+ PT k E X A,
      ∀ x ∈ X.periods σ, ∀ a, P (PT.rmul k E X a x) = PT.rmul k E X (algebraMap K A (L a)) x := by
  have := h.domain
  obtain ⟨P, hP⟩ := X.exists_semi_operator h.toPeriodAction
    (fun (c : K) g => h.fixed c g) (fun (_ : Unit) _ => 1)
    (by
      intro i j a b _ hb he
      simp only [mul_one] at he
      obtain ⟨c, hc⟩ := h.frac a b hb he
      exact ⟨rfl, c, by rw [Algebra.smul_def, hc]; rfl⟩)
    (fun _ => L)
  exact ⟨P, fun x hx => hP () x (fun g => by rw [hx g, PT.rmul_one, LinearMap.id_apply])⟩

/-- A coefficient operator (`L` applied on the scalars of periods).
Only determined on the period span. -/
@[no_expose] def operator : PT k E X A →+ PT k E X A :=
  (exists_operator h X L).choose

theorem operator_apply {x : PT k E X A} (hx : x ∈ X.periods σ) (a : A) :
    h.operator X L (PT.rmul k E X a x) = PT.rmul k E X (algebraMap K A (L a)) x :=
  (exists_operator h X L).choose_spec x hx a

variable {X} {Y : FRep E G}

theorem operator_fixed (hL : L 1 = 1) {x : PT k E X A} (hx : x ∈ X.periods σ) :
    h.operator X L x = x := by
  simpa only [hL, map_one, PT.rmul_one, LinearMap.id_apply] using h.operator_apply X L hx 1

theorem operator_mem {x : PT k E X A} (hx : x ∈ X.periodSpan σ) :
    h.operator X L x ∈ X.periods σ := by
  refine FRep.periodSpan_induction x hx ?_ ?_
  · intro a y hy
    rw [h.operator_apply X L hy]
    exact h.rmul_mem_periods X (h.fixed _) hy
  · intro _ _ ih ih'
    rw [map_add]
    exact (X.periods σ).add_mem ih ih'

theorem operator_map (f : X.Hom Y) {x : PT k E X A} (hx : x ∈ X.periodSpan σ) :
    h.operator Y L (PT.map f.toLinearMap LinearMap.id x) =
      PT.map f.toLinearMap LinearMap.id (h.operator X L x) := by
  refine FRep.periodSpan_induction x hx ?_ ?_
  · intro a y hy
    rw [h.operator_apply X L hy,
      ← PT.one_tmul_smul, PT.map_id_right_smul, PT.one_tmul_smul,
      h.operator_apply Y L (FRep.map_left_mem_periods f hy),
      ← PT.one_tmul_smul, ← PT.one_tmul_smul, PT.map_id_right_smul]
  · intro _ _ ih ih'
    rw [map_add, map_add, ih, ih', map_add, map_add]

end RegularAction

end OAI.NumberTheory.Langlands
