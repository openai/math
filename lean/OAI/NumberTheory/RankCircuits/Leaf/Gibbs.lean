module

public import OAI.NumberTheory.RankCircuits.Leaf.Channel
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Gibbs and Gaussian kernels
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Leaf

variable {P A B : Type}

/-- Define mass proportional to exp of minus cost. -/
def partition (c : A → ℝ) : ℝ :=
  ∑ᶠ x, Real.exp (-c x)

theorem le_partition [Finite A] (c : A → ℝ) (x : A) :
    Real.exp (-c x) ≤ partition c := by
  let := Fintype.ofFinite A
  rw [partition, finsum_eq_sum_of_fintype]
  apply Finset.single_le_sum _ (Finset.mem_univ x)
  exact fun _ _ => Real.exp_nonneg _

section
variable [Finite A] [Nonempty A]

theorem partition_pos (c : A → ℝ) : 0 < partition c :=
  (Real.exp_pos _).trans_le (le_partition c (Classical.ofNonempty))

def gibbs (c : A → ℝ) : Prob A :=
  Prob.ofMass (fun x => Real.exp (-c x) / partition c)
    (fun _ => div_nonneg (Real.exp_nonneg _) (partition_pos c).le) (by
      let := Fintype.ofFinite A
      simp only [div_eq_mul_inv]
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
        ← div_eq_mul_inv]
      exact div_self (partition_pos c).ne')

theorem mass_gibbs (c : A → ℝ) (x : A) :
    (gibbs c).mass x = Real.exp (-c x) / partition c :=
  Prob.mass_ofMass ..

theorem gibbs_tail {c : A → ℝ} {u : A} (hu : c u ≤ 0) (T : ℝ) :
    (gibbs c).event (fun x => T ≤ c x) ≤ Nat.card A * Real.exp (-T) := by
  have hp : 1 ≤ partition c := (Real.one_le_exp (neg_nonneg.mpr hu)).trans (le_partition c u)
  let := Fintype.ofFinite A
  rw [Prob.event, Prob.avg_eq_sum]
  calc _ ≤ ∑ _x : A, Real.exp (-T) := by
        apply Finset.sum_le_sum
        intro x _
        rw [mass_gibbs]
        split
        · rename_i hx
          rw [mul_one]
          exact (div_le_self (Real.exp_nonneg _) hp).trans
            (Real.exp_le_exp.mpr (neg_le_neg hx))
        · rw [mul_zero]
          exact Real.exp_nonneg _
       _ = _ := by simp [Nat.card_eq_fintype_card]

theorem gibbs_tv_mono [Finite B] [Nonempty B]
    {c : A → ℝ} {d : B → ℝ} (hle : partition d ≤ partition c)
    (e : A ≃ B) {ε : ℝ} (hε : 0 ≤ ε)
    (bad : A → Prop) (hg : ∀ x, ¬bad x → d (e x) ≤ c x + ε) :
    (gibbs c).tv ((gibbs d).map e.symm) ≤ ε + (gibbs c).event bad := by
  apply Prob.tv_le_bad _ _ bad hε
  intro x hx
  have hmap := (gibbs d).mass_map_inj e.symm.injective (e x)
  rw [e.symm_apply_apply] at hmap
  rw [hmap, mass_gibbs, mass_gibbs, ← mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_left (Real.exp_nonneg _) (partition_pos d) hle)
  apply div_le_div_of_nonneg_right _ (partition_pos c).le
  calc _ ≤ Real.exp (-ε) * Real.exp (-c x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-ε)]) (Real.exp_nonneg _)
       _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [hg x hx]

theorem tv_gibbs [Finite B] [Nonempty B]
    (c : A → ℝ) (d : B → ℝ) (e : A ≃ B) {ε : ℝ} (hε : 0 ≤ ε)
    (bad : A → Prop) (bad' : B → Prop)
    (hg : ∀ x, ¬bad x → d (e x) ≤ c x + ε)
    (hg' : ∀ y, ¬bad' y → c (e.symm y) ≤ d y + ε) :
    ((gibbs c).map e).tv (gibbs d) ≤
      ε + max ((gibbs c).event bad) ((gibbs d).event bad') := by
  rcases le_total (partition c) (partition d) with h | h
  · rw [Prob.tv_comm]
    exact (gibbs_tv_mono h e.symm hε bad' hg').trans (by gcongr; exact le_max_right ..)
  · rw [← Prob.tv_equiv _ _ e.symm]
    simp only [Prob.map_map, Equiv.symm_apply_apply, Prob.map_id]
    exact (gibbs_tv_mono h e hε bad hg).trans (by gcongr; exact le_max_left ..)

theorem map_gibbs [Finite B] [Nonempty B] (c : A → ℝ) (e : A ≃ B) :
    (gibbs c).map e = gibbs (fun y => c (e.symm y)) := by
  have hp : partition (fun y => c (e.symm y)) = partition c := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    rw [partition, partition, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Equiv.sum_comp e.symm (fun x => Real.exp (-c x))
  apply Prob.mass_ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Prob.mass_map_inj _ e.injective, mass_gibbs, mass_gibbs, hp, e.symm_apply_apply]

theorem prod_gibbs [Finite B] [Nonempty B] (c : A → ℝ) (d : B → ℝ) :
    (gibbs c).prod (gibbs d) = gibbs (fun z => c z.1 + d z.2) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have hp : partition (fun z : A × B => c z.1 + d z.2) = partition c * partition d := by
    simp only [partition, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, neg_add,
      Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]
  apply Prob.mass_ext
  intro z
  rw [Prob.mass_prod, mass_gibbs, mass_gibbs, mass_gibbs, hp,
    neg_add, Real.exp_add, div_mul_div_comm]

end

/-- Additive-noise kernel. -/
def noise [Add A] (q : Prob A) (x : A) : Prob A := q.map (x+·)

def Channel.noisy [Finite A] [Add A] (q : Prob A) (X : P → A) : Channel P :=
  ⟨A, fun p => noise q (X p)⟩

theorem noise_prod [Add A] [Add B] (q : Prob A) (r : Prob B) (z : A × B) :
    noise (q.prod r) z = (noise q z.1).prod (noise r z.2) := rfl

theorem noise_gibbs [AddCommGroup A] [Finite A] (c : A → ℝ) (x : A) :
    noise (gibbs c) x = gibbs (fun y => c (y-x)) := by
  simpa [noise, sub_eq_add_neg, add_comm] using map_gibbs c (Equiv.addLeft x)

def torLift {n : ℕ} (z : ZMod n) : ℝ :=
  z.valMinAbs

/-- Multivariate Gibbs noise on a discrete torus. Typically q is quadratic. -/
def gaussian (n : ℕ) [NeZero n] {ι : Type} [Finite ι]
    (q : (ι → ℝ) → ℝ) : Prob (ι → ZMod n) :=
  gibbs (fun z => q (fun i => torLift (z i)))

def gaussian1 (n : ℕ) [NeZero n] (σ : ℝ) : Prob (ZMod n) :=
  gibbs (fun z => (torLift z / σ)^2)

end OAI.NumberTheory.RankCircuits.Leaf
