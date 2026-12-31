module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngularAPI
public import OAI.NumberTheory.Langlands.SU2.Frame
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Angular identity in a three-dimensional frame
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.LocalLaw.AngleProof
open scoped RealInnerProductSpace
open LieAlg

variable {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A basis on which the angular action lives on the first three generators.
If there are additional generators, we ask for faithfulness on the first three. -/
structure Frame (J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)) (κ : Type) [Fintype κ] where
  b : OrthonormalBasis (Fin 3 ⊕ κ) ℝ (LieAlg G)
  extra_zero (k) : J (b (.inr k)) = 0
  detects (_ : κ) (x) : J x = 0 → ∀ i, ⟪b (.inl i), x⟫ = 0

namespace Frame

variable {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)}
  {κ : Type} [Fintype κ] (F : Frame J κ)

local notation "E" i:max => F.b (Sum.inl i)

/-- Bracket constant. -/
def c := ⟪E 0, ⁅E 1, E 2⁆⟫

-- Cyclic indexing
section
variable (i : Fin 3)

lemma rot1 : i+1+1 = i+2 := by rw [add_assoc]; rfl
lemma rot2 : i+1+2 = i := by fin_cases i <;> rfl
lemma rot3 : i+2+1 = i := by fin_cases i <;> rfl
lemma rot4 : i+2+2 = i+1 := by fin_cases i <;> rfl


lemma sum_rot {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp (Equiv.addLeft i) f).symm

lemma cases_rot (j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cyc {A : Type*} [AddCommMonoid A] (f : Fin 3 → Fin 3 → A) (h : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, (f (i+1) (i+2) + f (i+2) (i+1)) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, h, h, h]
  change _ = (f 1 2 + f 2 1) + (f 2 0 + f 0 2) + (f 0 1 + f 1 0)
  ac_rfl

end

def D (i : Fin 3) :=
  J (E (i+1)) * J (E (i+2)) - J (E (i+2)) * J (E (i+1))

private lemma cyclic_bracket (h : Angular J) (x) :
    (2:ℝ) • J x = ∑ i, ⟪x, ⁅E (i+1), E (i+2)⁆⟫ • F.D i := by
  rw [h.bracket F.b x]
  simp [Fintype.sum_sum_type, F.extra_zero]
  rw [cyc _ (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← lie_skew (E (i+2)), inner_neg_right, neg_smul, D, smul_sub, sub_eq_add_neg]

variable [IsCompactLie G]

private lemma c_eq (i) : F.c = ⟪E i, ⁅E (i+1), E (i+2)⁆⟫ := by
  fin_cases i
  · rfl
  · rw [← inner_lie, real_inner_comm]
    rfl
  · rw [c, ← inner_lie, real_inner_comm]
    rfl

theorem frame_bracket (h : Angular J) (i) : (2:ℝ) • J (E i) = F.c • F.D i := by
  rw [F.cyclic_bracket h, sum_rot i, rot1, rot2, rot3, rot4, F.c_eq i]
  rw [← inner_lie (E i) (E i), lie_self, inner_zero_left, zero_smul, add_zero,
    ← lie_skew (E (i+2)) (E i), inner_neg_right, ← inner_lie (E i) (E i),
    lie_self, inner_zero_left, neg_zero, zero_smul, add_zero]

omit [IsCompactLie G] in
theorem some_ne (hne : J ≠ 0) : ∃ i, J (E i) ≠ 0 := by
  by_contra! hz
  apply hne
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply, ← F.b.sum_repr' x, map_sum, Fintype.sum_sum_type]
  simp [hz, F.extra_zero]

theorem c_ne (h : Angular J) (hne : J ≠ 0) : F.c ≠ 0 := by
  obtain ⟨i,hi⟩ := F.some_ne hne
  intro he
  have := F.frame_bracket h i
  rw [he, zero_smul, smul_eq_zero] at this
  exact hi (this.resolve_left (by norm_num))

private lemma no_tail (h : Angular J) (k : κ) (i) :
    ⟪F.b (.inr k), ⁅E (i+1), E (i+2)⁆⟫ = 0 := by
  let a j := ⟪F.b (.inr k), ⁅E (j+1), E (j+2)⁆⟫
  let x := ∑ j, a j • E j
  have hz : (2:ℝ) • J x = 0 := calc
    _ = ∑ j, a j • ((2:ℝ) • J (E j)) := by
      unfold x
      rw [map_sum, Finset.smul_sum]
      simp only [map_smul, smul_comm (2:ℝ) (a _)]
    _ = F.c • ∑ j, a j • F.D j := by
      simp only [F.frame_bracket h, Finset.smul_sum, smul_comm F.c (a _)]
    _ = 0 := by rw [← F.cyclic_bracket h, F.extra_zero, smul_zero, smul_zero]
  have := F.detects k x ((smul_eq_zero.mp hz).resolve_left (by norm_num)) i
  classical
  simpa [x, inner_sum, real_inner_smul_right, F.b.inner_eq_ite] using this

theorem cyclic (h : Angular J) (i) :
    ⁅E i, E (i+1)⁆ = F.c • E (i+2) := by
  suffices hw : ∀ j, ⁅E (j+1), E (j+2)⁆ = F.c • E j by
    simpa only [rot3, rot4] using hw (i+2)
  intro j
  rw [← F.b.sum_repr' ⁅E (j+1), E (j+2)⁆, Fintype.sum_sum_type, sum_rot j]
  simp only [F.no_tail h, zero_smul, Finset.sum_const_zero, add_zero]
  rw [← F.c_eq j, ← inner_lie, lie_self, inner_zero_left, zero_smul, add_zero,
    ← lie_skew (E (j+1)), inner_neg_right, ← inner_lie, lie_self,
    inner_zero_left, neg_zero, zero_smul, add_zero]

def Integrates (q : SU2 →ₜ* G) :=
  ∀ i, LieAlg.map q (SU2.axis (SU2.tri i)) = (2 / F.c) • E i

theorem integrates (h : Angular J) (hne : J ≠ 0) :
    ∃ q, F.Integrates q := by
  apply SU2.exists_frame
  intro i
  rw [smul_lie, lie_smul, F.cyclic h]
  simp only [smul_smul]
  congr 1
  field_simp [F.c_ne h hne]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Frame
