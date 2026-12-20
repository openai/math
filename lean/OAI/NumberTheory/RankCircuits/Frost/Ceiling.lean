module

public import OAI.NumberTheory.RankCircuits.Frost.Crayon
public import OAI.NumberTheory.RankCircuits.Rectangle.Handling

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square Module

variable {L : Type}

def Trim (k : Kit K) (w : ℝ) (f : α → L → 𝓞 K) : Prop :=
  ∀ a i, |(k.coord L (f a) i : ℝ)| ≤ exp w

variable {k : Kit K} {f : α → L → 𝓞 K} {w : ℝ}

lemma Trim.width (h : Trim k w f) (i : L) : Width (fun a => f a i) (k.surcharge + w) :=
  fun _ a => k.size_fwd (fun j => h a (i,j)) _

section

variable {I : Type} (s : I → Stamp) (n : ℕ)

def profiles (ij : I × Gal(K/ℚ)) := entry n (s ij.1) ij.2

lemma sep_profiles (h : ∀ i j, i ≠ j → (s i).b ≤ (s j).a ∨ (s j).b ≤ (s i).a) :
    Separate (profiles (K := K) s n) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h' (e : a = b)
  subst b
  rw [Set.disjoint_left]
  intro x (hx : (s i).a < x ∧ x < (s i).b) (hy : (s j).a < x ∧ x < (s j).b)
  rcases h i j (fun e => h' (by rw [e])) with l|l <;> linarith

lemma ell_le (s : Stamp) : s.ell ≤ 1 :=
  (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)).trans
    (by linarith [((div_le_iff₀ s.pos).mpr s.b_le)])

variable [Fintype I] [IsGalois ℚ K]

lemma sum_aut (g : I → ℝ) : wt K * ∑ i : I × Gal(K/ℚ), g i.1 = ∑ i, g i := by
  have pos : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  simp [wt,Fintype.sum_prod_type, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    ← Finset.mul_sum, pos.ne']

lemma ell_profiles :
    ell (profiles (K := K) s n) = ∑ i, (s i).m n * (s i).ell :=
  sum_aut (K := K) (fun i => (s i).m n * (s i).ell)

lemma breadth_profiles :
    breadth (profiles (K := K) s n) = ∑ i, ((s i).m n : ℝ) :=
  sum_aut (K := K) (fun i => (s i).m n)

lemma target_profiles :
    n * (∑ i, (s i).t * (s i).ell) ≤ ell (profiles (K := K) s n) := by
  rw [Finset.mul_sum, ell_profiles]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (s i).ell_pos.le

lemma ell_le_breadth_profiles :
    ell (profiles (K := K) s n) ≤ breadth (profiles (K := K) s n) := by
  rw [ell_profiles, breadth_profiles]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (by positivity) (ell_le _)

lemma breadth_le_profiles {b : ℝ} (bound : ∀ i, (s i).t ≤ b) :
    breadth (profiles (K := K) s n) ≤ Nat.card I * (n*b+1) := by
  rw [breadth_profiles,show Nat.card I * (n*b+1) = ∑ _i : I, (n*b+1) by simp [mul_add]]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (s i).t_pos.le)).le
  gcongr
  exact bound i

variable [Fintype L] [Harvest P]

def slush (n b d w over : ℝ) :=
  over + 100 * log (4 + (over + w) + 2 * (d*(n*b+1)))

lemma ceiling (x : Desk P α)
    (sep : ∀ i j, i ≠ j → (s i).b ≤ (s j).a ∨ (s j).b ≤ (s i).a)
    {b : ℝ} (bound : ∀ i, (s i).t ≤ b)
    (hw : 0 ≤ w) (trim : Trim k w f)
    (tag : ∀ i σ j, x.Tagged (entry n (s i) σ) (fun a => f a j)) :
    x.H f ≤ finrank ℚ K * (Nat.card L : ℝ) *
      (max 0 (w - n * ∑ i, (s i).t * (s i).ell) + slush n b (Nat.card I) w k.surcharge) := by
  rw [mul_assoc,Nat.card_eq_fintype_card (α := L),
    ← inv_mul_le_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))]
  apply (Harvest.low x _ (sep_profiles s n sep) f (fun _ => tag _ _) _
    (add_nonneg k.surcharge_nonneg hw) trim.width).trans
  gcongr 1
  have surv := k.surcharge_nonneg
  have low := target_profiles (K := K) s n
  have e := ell_le_breadth_profiles (K := K) s n
  have r := breadth_le_profiles (K := K) s n bound
  have nn : 0 ≤ ell (profiles (K := K) s n) := by
    rw [ell_profiles]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (s i).ell_pos.le
  rw [slush,← add_assoc (max _ _) k.surcharge]
  apply add_le_add
  · rw [← max_add_add_right]
    gcongr 1 <;> linarith
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)

end

end OAI.NumberTheory.RankCircuits.Frost
