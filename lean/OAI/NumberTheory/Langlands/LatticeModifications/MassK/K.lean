module

public import OAI.NumberTheory.Langlands.IsCharge
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Mass completion (for reading price bounds)

Generic bridge for interpreting “norm” in lines 11ff. In particular
`extension_iff`: saying an operation (additive on triangles) has a given
bound as a functional on the **mass space** K is the same as saying it
satisfies that bound on each individual object in terms of its mass. Thus
for reading any of the object bounds for a measurement (issuance on one
earlier section setting, or finite refinement payment on one paid stage,
merger usage, etc.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MassK

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (C : TriCat)

/-- Triangle relations. -/
def relations : Submodule 𝕜 (C →₀ 𝕜) := Submodule.span 𝕜
  {r | ∃ A X B, C.ext A X B ∧
    r = Finsupp.single X 1 - (Finsupp.single A 1 + Finsupp.single B 1)}

abbrev K0 := (C →₀ 𝕜) ⧸ relations 𝕜 C

variable {C}

def cls (X : C) : K0 𝕜 C := (relations 𝕜 C).mkQ (Finsupp.single X 1)

open scoped NNReal

/-- Possible costs `∑ ‖cᵢ‖ * m Xᵢ` of expressions `x = ∑ cᵢ [Xᵢ]`. -/
inductive Cost (m : C → ℝ≥0) : K0 𝕜 C → ℝ → Prop
  | zero : Cost m 0 0
  | cls (X : C) (z : 𝕜) : Cost m (z • cls 𝕜 X) (‖z‖ * m X)
  | add {x y a b} : Cost m x a → Cost m y b → Cost m (x + y) (a + b)

variable {𝕜} {m : C → ℝ≥0} {x : K0 𝕜 C} {a : ℝ}

lemma Cost.nonnegative (h : Cost 𝕜 m x a) : 0 ≤ a := by
  induction h with
  | zero => exact le_rfl
  | cls X z => exact mul_nonneg (norm_nonneg _) (m X).property
  | add _ _ l r => exact add_nonneg l r

lemma Cost.scale (h : Cost 𝕜 m x a) (c : 𝕜) : Cost 𝕜 m (c • x) (‖c‖ * a) := by
  induction h with
  | zero => rw [smul_zero, mul_zero]; exact .zero
  | cls => rw [smul_smul, ← mul_assoc, ← norm_mul]; exact .cls ..
  | add _ _ l r => rw [smul_add, mul_add]; exact .add l r

lemma exists_cost (m : C → ℝ≥0) (x : K0 𝕜 C) : ∃ a, Cost 𝕜 m x a := by
  obtain ⟨x, rfl⟩ := (relations 𝕜 C).mkQ_surjective x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact ⟨_, .zero⟩
  | add _ _ l r =>
    rw [map_add]
    exact ⟨_, .add l.choose_spec r.choose_spec⟩
  | single X z =>
    rw [← Finsupp.smul_single_one, map_smul]
    exact ⟨_, .cls ..⟩

def gauge (m : C → ℝ≥0) (x : K0 𝕜 C) : ℝ := sInf {a | Cost 𝕜 m x a}

lemma Cost.bound (h : Cost 𝕜 m x a) : gauge m x ≤ a :=
  csInf_le ⟨0, fun _ h => Cost.nonnegative h⟩ h

lemma lower (h : ∀ b, Cost 𝕜 m x b → a ≤ b) : a ≤ gauge m x :=
  le_csInf (exists_cost _ _) h

lemma lower_mul {c} (hc : 0 ≤ c) (h : ∀ b, Cost 𝕜 m x b → a ≤ c * b) :
    a ≤ c * gauge m x := by
  rcases hc.eq_or_lt with hc | hc
  · subst c
    simpa using h _ (exists_cost m x).choose_spec
  · exact (div_le_iff₀' hc).mp (lower fun b e => (div_le_iff₀' hc).mpr (h b e))

variable (𝕜)

/-- The mass seminorm. -/
def sn (m : C → ℝ≥0) : Seminorm 𝕜 (K0 𝕜 C) :=
  .ofSMulLE (gauge m)
    (le_antisymm (Cost.bound .zero) (lower fun _ h => h.nonnegative))
    (fun _ _ => sub_le_iff_le_add.mp (lower fun _ l =>
      sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp (lower fun _ r =>
        sub_le_iff_le_add'.mpr (l.add r).bound))))
    (fun c _ => lower_mul (norm_nonneg _) fun _ h => (h.scale c).bound)

open UniformSpace Completion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Object bounds interpreted as operator norm bounds on mass space.
The `letI`s install the mass norm on `K0`. -/
theorem extension_iff (W : C → F) (h : IsCharge W) (m : C → ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) :
    letI := (sn 𝕜 m).toAddGroupSeminorm.toSeminormedAddCommGroup
    letI : NormedSpace 𝕜 (K0 𝕜 C) := ⟨fun z x => ((sn 𝕜 m).smul' z x).le⟩
    (∀ X, ‖W X‖ ≤ r * m X) ↔
      ∃! L : Completion (K0 𝕜 C) →L[𝕜] F,
        ‖L‖ ≤ r ∧ ∀ X, L (cls 𝕜 X) = W X := by
  let := (sn 𝕜 m).toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace 𝕜 (K0 𝕜 C) := ⟨fun z x => ((sn 𝕜 m).smul' z x).le⟩
  let lin := Finsupp.linearCombination 𝕜 W
  constructor
  · intro bound
    have rel : relations 𝕜 C ≤ LinearMap.ker lin := by
      rw [relations, Submodule.span_le]
      rintro _ ⟨A, X, B, t, rfl⟩
      simp [lin, h t]
    let f := (relations 𝕜 C).liftQ lin rel
    have gen (X : C) : f (cls 𝕜 X) = W X := by
      change lin _ = _
      simp [lin]
    let e : K0 𝕜 C →ₗ[𝕜] Completion (K0 𝕜 C) := toComplₗᵢ.toLinearMap
    have de : DenseRange e := Completion.denseRange_coe
    have aux {x b} (u : Cost 𝕜 m x b) : ‖f x‖ ≤ r * b := by
      induction u with
      | zero => simp
      | cls X z =>
        rw [map_smul, norm_smul, gen, mul_left_comm r]
        exact mul_le_mul_of_nonneg_left (bound X) (norm_nonneg z)
      | add _ _ l r =>
        rw [map_add, mul_add]
        exact (norm_add_le ..).trans (add_le_add l r)
    have ff (x) : ‖f x‖ ≤ r * ‖e x‖ := by
      change _ ≤ r * ‖(x : Completion (K0 𝕜 C))‖
      rw [norm_coe]
      exact lower_mul hr (fun _ => aux)
    refine ⟨f.extendOfNorm e, ⟨LinearMap.opNorm_extendOfNorm_le de hr ff,
      fun X => (LinearMap.extendOfNorm_eq de ⟨_, ff⟩ _).trans (gen X)⟩,
      fun L hl => (LinearMap.extendOfNorm_unique de r ff L ?_).symm⟩
    apply LinearMap.ext
    intro x
    obtain ⟨_, u⟩ := exists_cost m x
    induction u with
    | zero => rw [map_zero, map_zero]
    | cls X z =>
      rw [map_smul, map_smul, gen]
      exact congrArg (z • ·) (hl.2 X)
    | add _ _ l r => rw [map_add, map_add, l, r]
  · rintro ⟨L, ⟨lb, gen⟩, -⟩ X
    rw [← gen]
    refine (L.le_of_opNorm_le lb _).trans (mul_le_mul_of_nonneg_left ?_ hr)
    rw [norm_coe]
    change gauge m _ ≤ _
    simpa only [one_smul, norm_one, one_mul] using
      Cost.bound (Cost.cls (m := m) X (1 : 𝕜))

end OAI.NumberTheory.Langlands.LatticeModifications.MassK
