module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Paying by two margins

A containment test and a visibility (delivery at full thickness) test.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands Combinatorics.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {ι : Type*} {A : FB C} {H m ε tol : ℝ} {l u : ι → ℝ}

theorem array_visible (B : FB C) (v : Sb (win H B))
    (I : Finset ι) (s : ι → Sb (win H A)) (r : ι → Sb (win H B))
    (hs : ∀ i ∈ I, r i ≠ ⊥ →
      m ≤ len C (win 1 A) - (len C).profile (s i).quot 0) :
    m * gap (I.sup r) v ≤
      gap (I.sup fun i => (s i).tensor (r i)) ((⊤ : Sb (win H A)).tensor v) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [gap_bot_left]
  | insert i I _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, gap_chain, gap_chain, mul_add]
      refine add_le_add ?_ (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))
      by_cases h : r i = ⊥
      · rw [h, gap_bot_left, mul_zero]
        exact gap_nonneg ..
      refine (mul_gap_le_gap_tensor (hs i (Finset.mem_insert_self ..) h)
        _ _ (killed_win H B)).trans (gap_anti_right ?_ _)
      rw [Sb.tensor_sup]
      refine sup_le_sup (Finset.sup_le fun j hj => ?_) le_rfl
      exact Sb.tensor_mono le_top (Finset.le_sup hj)

variable [Fintype ι]

/-- Two-array cost comparison under a sample-wise perturbation. -/
theorem array_cost {s v : ι → Sb (win H A)}
    (h : ∀ i, gap (s i) (v i) ≤ ε)
    {B : FB C} (r : ι → Sb (win H B)) :
    gap (Finset.univ.sup fun i => (s i).tensor (r i))
      (Finset.univ.sup fun i => (v i).tensor (r i)) ≤ ε * ∑ i, thick (r i) := by
  rw [Finset.mul_sum]
  exact (gap_sup ..).trans (Finset.sum_le_sum fun i _ =>
    (gap_tensor _ _ _ (killed_win ..)).trans
      (mul_le_mul_of_nonneg_right (h i) (thick_nonneg _)))

private theorem two_err {R : Type*} [Lattice R] [Ranked R] {v s v' s' : R} {a b : ℝ}
    (h : gap s' v' ≤ a) (h' : gap v s ≤ b) :
    gap s' s ≤ gap v' v + (b + a) := by
  linarith [gap_triangle s' v' s, gap_triangle v' v s]

/-- Charge perturbations of the samples. -/
theorem Pays.edit {s v : ι → Sb (win H A)}
    (h : Pays H s m l u tol)
    (hsv : ∀ i, gap (s i) (v i) ≤ ε)
    (hvs : ∀ i, gap (v i) (s i) ≤ ε) :
    Pays H v m l u (tol + ε) := by
  intro B r r'
  apply (h B r r').trans
  have h₁ := array_cost hsv r'
  have h₂ := array_cost hvs r
  rw [add_mul, Finset.sum_add_distrib, mul_add ε]
  linarith only [two_err h₁ h₂]

/-- Pay from the two tests. `D` witnesses visibility *before* paying;
it need only deliver the mass in initial **image** (as seen modulo
the maximal ideal). -/
theorem pays_of_margins {s : ι → Sb (win H A)}
    (D : ι → Sb (win H A))
    (contain : ∀ i, gap (s i) (spend (l i) ⊤) ≤ ε)
    (deliver : ∀ i, gap (spend (u i) (D i)) (s i) ≤ ε)
    (thickness : ∀ i, u i < H →
      m ≤ len C (win 1 A) - (len C).profile (D i).quot 0) :
    Pays H s m l u ε := by
  intro B r r'
  apply (array_visible _ _ _ D _ ?_).trans
  · rw [tensor_fin_sup, Finset.sum_add_distrib, mul_add]
    have hu := array_cost deliver r'
    have hl := array_cost contain r
    simp_rw [tensor_spend_left, ← tensor_spend_right] at hu hl
    exact two_err hu hl
  · intro i _ hi
    apply thickness i
    exact lt_of_not_ge fun h => hi (spend_killed ((killed_win ..).mono h) _)

/-- Free deletion. -/
theorem pays_zero_of_thickness {s : ι → Sb (win H A)}
    (thickness : ∀ i, (0:ℝ) < H →
      m ≤ len C (win 1 A) - (len C).profile (s i).quot 0) :
    Pays H s m 0 0 0 := by
  apply pays_of_margins s _ _ thickness
  · simp
  · simp

theorem pays_top (A : FB C) (H : ℝ) :
    Pays H (fun _ : ι => (⊤ : Sb (win H A))) (len C (win 1 A)) 0 0 0 := by
  apply pays_zero_of_thickness
  intro _ _
  have he : (0 : Mor 0 (⊤ : Sb (win H A)).quot).Epic := by
    let T := (⊤ : Sb (win H A))
    have hz : T.proj = 0 := by
      apply Mor.ext
      intro x
      have hx : x ∈ T.proj.ker := by rw [T.ker_proj]; trivial
      simpa using (Mor.mem_ker ..).mp hx
    apply Mor.Epic.of_seq (f := (0 : Mor (win H A) 0))
    rw [Mor.zero_seq, ← hz]
    exact T.proj_epic
  rw [le_sub_self_iff]
  simpa using (len C).profile_epic he 0

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
