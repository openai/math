module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.PX
public import OAI.NumberTheory.Transcendence.Deep.N.Frobenius
public import OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis

/-!
# Two-root Kummer tower of a p-adic Gauss field

We use branches (root choices) as input. Y is the Gauss extension
from roots of X; T further adjoins roots of unity. T does not depend
on the branch; T/Y has the usual cyclotomic basis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N

open Ultrametric IntermediateField Module Polynomial
open scoped Ultrametric.SubfieldInstances

section Degree

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem adjoin_pow {n : ℕ} [NeZero n] {x : L} {b : F} (hx : x ^ n = algebraMap F L b) :
    FiniteDimensional F (↥(F⟮x⟯)) ∧ finrank F (↥(F⟮x⟯)) ≤ n := by
  have hm := monic_X_pow_sub_C b (NeZero.ne n)
  have he : aeval x (X ^ n - C b) = 0 := by simp [hx]
  have hi : IsIntegral F x := ⟨_, hm, he⟩
  rw [adjoin.finrank hi]
  exact ⟨adjoin.finiteDimensional hi,
    (natDegree_le_natDegree (minpoly.min _ _ hm he)).trans_eq natDegree_X_pow_sub_C⟩

theorem extendScalars_eq_of_le {F₁ F₂ : IntermediateField F L} (h : F₁ ≤ F₂)
    {G : IntermediateField F₁ L}
    (h₁ : G ≤ extendScalars h)
    (h₂ : F₂ ≤ G.restrictScalars F) : extendScalars h = G := le_antisymm h₂ h₁

end Degree

variable (p : ℕ) [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p

lemma prime : p.Prime := Fact.out

lemma one_lt_p : 1 < (p : ℝ) := by exact_mod_cast (prime p).one_lt

lemma norm_p : ‖(p : Ω)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap K Ω), norm_algebraMap', PX.norm_p]

theorem discrete : DiscreteValues K :=
  DiscreteValues.of_zpow (one_lt_p p) fun _ => PX.abs_discrete p

/-- A root branch to all depths. -/
@[ext] structure Pair where
  x : ℕ → Ω
  z : ℕ → Ω
  xzero : x 0 = PX.Xc p
  prim (j) : IsPrimitiveRoot (z j) (p ^ j)
  xsucc (j) : x (j+1) ^ p = x j
  zsucc (j) : z (j+1) ^ p = z j

namespace Pair

variable {p} (w : Pair p) (j : ℕ)

lemma xpow : w.x j ^ p ^ j = PX.Xc p := by
  induction j with
  | zero => simp [w.xzero]
  | succ j ih => rwa [pow_succ', pow_mul, w.xsucc]

lemma zpow : w.z j ^ p ^ j = 1 := (w.prim j).pow_eq_one

lemma gx : IsGauss (algebraMap ℚ Ω) (w.x j) :=
  IsGauss.of_pow (by rw [w.xpow]; exact PX.isGauss_Xc p) (NeZero.pos (p^j))

@[simp] lemma norm_x : ‖w.x j‖ = 1 := (w.gx j).norm_eq_one
@[simp] lemma norm_z : ‖w.z j‖ = 1 := (w.prim j).norm_is_one (NeZero.ne _)

/-- Subtower from roots of X. -/
def Y := K⟮w.x j⟯

lemma Y_le {E : IntermediateField K Ω} :
    w.Y j ≤ E ↔ w.x j ∈ E := adjoin_simple_le_iff

lemma xm : w.x j ∈ w.Y j := (w.Y_le _).mp le_rfl

instance fdY : FiniteDimensional K (w.Y j) :=
  (adjoin_pow (b := PX.Xk p) (w.xpow j)).1

/-- Full tower. -/
def T := w.Y j ⊔ K⟮w.z j⟯

lemma YT : w.Y j ≤ w.T j := le_sup_left

lemma T_le {E : IntermediateField K Ω} :
    w.T j ≤ E ↔ w.x j ∈ E ∧ w.z j ∈ E :=
  sup_le_iff.trans (and_congr (w.Y_le j) adjoin_simple_le_iff)

lemma xmem : w.x j ∈ w.T j := w.YT j (w.xm j)

lemma zmem : w.z j ∈ w.T j := ((w.T_le _).mp le_rfl).2

private lemma zpow' : w.z j ^ p ^ j = algebraMap K Ω 1 := by rw [w.zpow, map_one]

instance fdT : FiniteDimensional K (w.T j) := by
  have := (adjoin_pow (w.zpow' j)).1
  unfold T
  infer_instance

lemma finrank_le : finrank K (w.T j) ≤ (p^j)^2 := by
  rw [sq]
  exact (finrank_sup_le (w.Y j) K⟮w.z j⟯).trans (Nat.mul_le_mul
    (adjoin_pow (b := PX.Xk p) (w.xpow j)).2 (adjoin_pow (w.zpow' j)).2)

lemma Ysucc : w.Y j ≤ w.Y (j+1) := by
  rw [w.Y_le, ← w.xsucc]
  exact pow_mem (w.xm _) _

lemma Tsucc : w.T j ≤ w.T (j+1) := by
  rw [w.T_le, ← w.xsucc, ← w.zsucc]
  exact ⟨pow_mem (w.xmem _) _, pow_mem (w.zmem _) _⟩

lemma mono : Monotone w.T := monotone_nat_of_le_succ w.Tsucc

lemma degree_le : Ultrametric.degree (w.Tsucc j) ≤ p^2 := by
  let x := w.x (j+1)
  let z := w.z (j+1)
  let F := w.T j
  let G : IntermediateField F Ω := (↥F)⟮x⟯ ⊔ (↥F)⟮z⟯
  have he : extendScalars (w.Tsucc j) = G :=
    extendScalars_eq_of_le _
      (sup_le (adjoin_simple_le_iff.mpr (w.xmem _)) (adjoin_simple_le_iff.mpr (w.zmem _)))
      ((w.T_le _).mpr ⟨show x ∈ G from adjoin_simple_le_iff.mp le_sup_left,
        show z ∈ G from adjoin_simple_le_iff.mp le_sup_right⟩)
  unfold Ultrametric.degree
  rw [he, sq]
  exact (finrank_sup_le (↥F)⟮x⟯ (↥F)⟮z⟯).trans (Nat.mul_le_mul
    (adjoin_pow (b := (⟨_, w.xmem j⟩ : F)) (w.xsucc j)).2
    (adjoin_pow (b := (⟨_, w.zmem j⟩ : F)) (w.zsucc j)).2)

lemma cycle : extendScalars (w.YT j) = (↥(w.Y j))⟮w.z j⟯ := by
  let G := (↥(w.Y j))⟮w.z j⟯
  apply extendScalars_eq_of_le
  · exact adjoin_simple_le_iff.mpr (w.zmem j)
  · rw [w.T_le]
    exact ⟨G.algebraMap_mem ⟨_, w.xm j⟩, mem_adjoin_simple_self (↥(w.Y j)) (w.z j)⟩

lemma root_mem {z : Ω} (hz : z ^ p ^ j = 1) : z ∈ w.T j := by
  obtain ⟨i,_,rfl⟩ := (w.prim j).eq_pow_of_pow_eq_one hz
  exact pow_mem (w.zmem j) _

lemma radical_mem {x : Ω} (hx : x ^ p ^ j = PX.Xc p) : x ∈ w.T j := by
  have h : (x / w.x j) ^ p ^ j = 1 := by
    rw [div_pow, hx, w.xpow, div_self (PX.Xc_ne _)]
  simpa [div_mul_cancel₀ _ (w.gx j).ne_zero] using
    mul_mem (w.root_mem j h) (w.xmem j)

lemma independent (w' : Pair p) : w.T j = w'.T j := by
  apply le_antisymm
  · exact (w.T_le _).mpr ⟨w'.radical_mem j (w.xpow j), w'.root_mem j (w.zpow j)⟩
  · exact (w'.T_le _).mpr ⟨w.radical_mem j (w'.xpow j), w.root_mem j (w'.zpow j)⟩

def xY : w.Y j := ⟨_, w.xm j⟩

lemma gy : IsGauss (algebraMap ℚ (w.Y j)) (w.xY j) := by
  apply (IsGauss.map_iff (algebraMap (w.Y j) Ω) (norm_algebraMap' Ω)).mp
  rw [← IsScalarTower.algebraMap_eq]
  exact w.gx j

theorem dense : DenseRange (w.gy j).evalRat := by
  let S := (w.gy j).closedField
  let i := algebraMap K (w.Y j)
  have hs : (PX.isGauss_Xk p).closedField ≤ S.comap i := by
    apply IsGauss.closedField_le
    · exact (w.gy j).isClosed_closedField.preimage (continuous_algebraMap _ _)
    · intro q
      show algebraMap K (w.Y j) _ ∈ S
      rw [← IsScalarTower.algebraMap_apply]
      exact (w.gy j).const_mem q
    · show i (PX.Xk p) ∈ S
      rw [show i (PX.Xk p) = w.xY j ^ p ^ j from Subtype.ext (w.xpow j).symm]
      exact S.pow_mem (w.gy j).var_mem _
  let G : IntermediateField K (w.Y j) := S.toIntermediateField
    fun a => hs ((PX.isGauss_Xk p).mem_closedField.mpr (PX.dense_evalRat p a))
  have h : w.Y j ≤ G.map (w.Y j).val :=
    (w.Y_le _).mpr (G.mem_map.mpr ⟨w.xY j, (w.gy j).var_mem, rfl⟩)
  intro y
  obtain ⟨z,hz,he⟩ := G.mem_map.mp (h y.property)
  rw [← (show z = y from Subtype.ext he)]
  exact (w.gy j).mem_closedField.mp hz

lemma discrete_norm (y : w.Y j) (hy : y ≠ 0) : ∃ m : ℤ, ‖y‖ = (p : ℝ) ^ m := by
  obtain ⟨r,hr⟩ := (w.gy j).norm_eq_const ((w.gy j).mem_closedField.mpr (w.dense j y))
  rw [IsScalarTower.algebraMap_apply ℚ K] at hr
  replace hr := hr.trans (norm_algebraMap' (w.Y j) (algebraMap ℚ K r))
  rw [hr]
  exact PX.abs_discrete p (norm_pos_iff.mp (hr ▸ norm_pos_iff.mpr hy))

lemma norm_pY : ‖(p : w.Y j)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap K (w.Y j))]
  exact (norm_algebraMap' (w.Y j) (p : K)).trans (PX.norm_p p)

theorem exists_sum {a : Ω} (ha : a ∈ w.T j) (hj : 0 < j) (ha' : ‖a‖ ≤ 1) :
    ∃ (n : ℕ) (c : Fin n → w.Y j), (∀ i, ‖c i‖ ≤ 1) ∧
      ∑ i, (c i : Ω) * w.z j ^ (i : ℕ) = a := by
  obtain _|j := j
  · exact False.elim (lt_irrefl _ hj)
  have ha₀ : a ∈ extendScalars (w.YT (j+1)) := ha
  rw [w.cycle] at ha₀
  obtain ⟨f,hf,he⟩ := (w.prim (j+1)).ultra_exists_aeval
    (w.norm_pY _) (w.discrete_norm _) a ha₀
  refine ⟨f.natDegree+1, fun i => f.coeff i, fun i => ?_, ?_⟩
  · exact (w.prim _).ultra_norm_coeff_le_one (w.norm_pY _) (w.discrete_norm _) f hf (he ▸ ha') _
  · rw [← he, aeval_def, eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rfl

abbrev Layer := extendScalars (w.YT j)

def ζ : w.Layer j := ⟨_, w.zmem j⟩

lemma primitive_ζ : IsPrimitiveRoot (w.ζ j) (p ^ j) :=
  IsPrimitiveRoot.of_map_of_injective (w.prim j) (algebraMap (w.Layer j) Ω).injective

theorem trace_pow (hj : 0 < j) (i : ℕ) (hi : ¬ p^(j-1) ∣ i) :
    Algebra.trace (w.Y j) (w.Layer j) (w.ζ j ^ i) = 0 := by
  obtain _|j := j
  · exact False.elim (lt_irrefl _ hj)
  exact (w.primitive_ζ (j+1)).ultra_trace_pow (w.norm_pY _) (w.discrete_norm _) i hi

end Pair

end OAI.NumberTheory.Transcendence.Deep.N
