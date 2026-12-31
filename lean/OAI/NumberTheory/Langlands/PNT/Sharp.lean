module

public import OAI.NumberTheory.Langlands.PNT.Basic
import OAI.NumberTheory.Langlands.PNT.Operations

/-! Sharp prime theorem with a specified implied constant. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT
open Real

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sharp PNT estimate with constant `C`. -/
def Sharp (S : Size ι) (w : ι → E) (d : E) (C : ℝ) : Prop :=
  ∀ X : ℝ, 1 ≤ X → ‖S.theta w X - X • d‖ ≤ C * √X * (1 + log X)^2

namespace Sharp
variable {κ : Type} {S : Size ι} {w v : ι → E} {d e : E} {C D : ℝ}

lemma nonneg (h : Sharp S w d C) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (h 1 le_rfl)

lemma mono (h : Sharp S w d C) (hle : C ≤ D) : Sharp S w d D :=
  fun X hX => (h X hX).trans (by gcongr)

lemma law (h : Sharp S w d C) : HasSharpPNT S w d :=
  hasSharpPNT_iff.mpr ⟨max C 1, lt_max_of_lt_right zero_lt_one, h.mono (le_max_left ..)⟩

lemma of_theta_eq {T : Size κ} {v : κ → E} (h : Sharp S w d C)
    (he : ∀ X : ℝ, T.theta v X = S.theta w X) : Sharp T v d C :=
  fun X hX => he X ▸ h X hX

lemma zero (S : Size ι) : Sharp S (fun _ => (0 : E)) 0 0 := by
  simp [Sharp, Size.theta]

lemma add (hw : Sharp S w d C) (hv : Sharp S v e D) :
    Sharp S (fun i => w i + v i) (d + e) (C + D) := by
  intro X hX
  simp only [Size.theta, smul_add, Finset.sum_add_distrib]
  rw [add_sub_add_comm, add_mul, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hw X hX) (hv X hX))

lemma sum {s : Finset κ} {w : κ → ι → E} {d : κ → E} {C : κ → ℝ}
    (h : ∀ j ∈ s, Sharp S (w j) (d j) (C j)) :
    Sharp S (fun i => ∑ j ∈ s, w j i) (∑ j ∈ s, d j) (∑ j ∈ s, C j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma smul_right {w : ι → ℝ} {d : ℝ} (h : Sharp S w d C) (x : E) :
    Sharp S (fun i => w i • x) (d • x) (C * ‖x‖) := by
  intro X hX
  simp only [Size.theta, smul_smul, ← Finset.sum_smul, ← sub_smul, norm_smul]
  rw [mul_right_comm C, mul_right_comm (C * √X)]
  exact mul_le_mul_of_nonneg_right (h X hX) (norm_nonneg _)

end Sharp

end OAI.NumberTheory.Langlands.PNT
