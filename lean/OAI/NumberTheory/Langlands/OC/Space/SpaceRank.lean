module

public import OAI.NumberTheory.Langlands.OC.MatExtra
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rank of a graded family and uniqueness

An additive nonnegative weight on spaces is the normalized dimension
if monotone in eventual dimensions and calibrated on one space
in each grade.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


namespace Space

variable {s : Scale} {X Y : Space s}

private lemma scale_pos (i : s.ι) (j : ℕ) : 0 < (s.K i : ℝ) ^ j :=
  pow_pos (Nat.cast_pos.mpr (s.K_pos i)) _

lemma tendsto_rank (X : Space s) :
    Tendsto (fun i ↦ Fintype.card (X.basis i) / (s.K i : ℝ) ^ X.grade)
      s.U (𝓝 X.rank) := by
  obtain ⟨C,h⟩ := X.bound
  apply s.tendsto_lim
  refine ⟨C,h.mono ?_⟩
  intro i hi
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (scale_pos ..)]
  exact_mod_cast hi

lemma rank_nonneg (X : Space s) : 0 ≤ X.rank :=
  ge_of_tendsto X.tendsto_rank (.of_forall fun _ ↦ by positivity)

lemma eventually_card_lt (g : X.grade = Y.grade) (k : X.rank < Y.rank) :
    ∀ᶠ i in s.U, Fintype.card (X.basis i) < Fintype.card (Y.basis i) := by
  filter_upwards [X.tendsto_rank.eventually_lt Y.tendsto_rank k] with i h
  rwa [g,div_lt_div_iff_of_pos_right (scale_pos ..),Nat.cast_lt] at h

lemma rank_unit (s : Scale) : (unit s).rank = 1 := by
  apply s.lim_eq
  simp [unit]

lemma rank_reg (s : Scale) : (reg s).rank = 1 := by
  apply s.lim_eq
  refine tendsto_const_nhds.congr (fun i ↦ ?_)
  simp [reg,Nat.ne_of_gt (s.K_pos i)]

lemma rank_bip (g : X.grade = Y.grade) : (X.bip Y).rank = X.rank + Y.rank := by
  apply s.lim_eq
  refine (X.tendsto_rank.add Y.tendsto_rank).congr (fun i ↦ ?_)
  simp [bip,g,add_div]

lemma rank_tensor (X Y : Space s) : (X.tensor Y).rank = X.rank * Y.rank := by
  apply s.lim_eq
  refine (X.tendsto_rank.mul Y.tendsto_rank).congr (fun i ↦ ?_)
  simp [tensor,pow_add,div_mul_div_comm]

lemma exists_rank (s : Scale) {t : ℝ} (ht : 0 ≤ t) :
    ∃ X : Space s, X.grade = 1 ∧ X.rank = t := by
  have hk : Tendsto (fun i ↦ (s.K i : ℝ)) s.U atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i ↦ Nat.le_self_pow (by decide : 2 ≠ 0) _) s.grows)
  let f := fun i ↦ ⌊t * s.K i⌋₊
  have hl i : (f i : ℝ) ≤ t * s.K i := Nat.floor_le (by positivity)
  let X : Space s :=
    { grade := 1
      basis := fun i ↦ Fin (f i)
      bound := by
        refine ⟨⌈t⌉₊,.of_forall fun i ↦ ?_⟩
        rw [Fintype.card_fin,pow_one]
        exact_mod_cast (hl i).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)) }
  refine ⟨X,rfl,s.lim_eq ?_⟩
  simp only [X,Fintype.card_fin,pow_one]
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hk).const_sub t
  rw [sub_zero] at h
  have k i : 0 < (s.K i : ℝ) := Nat.cast_pos.mpr (s.K_pos i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun i ↦ ?_) (fun i ↦ (div_le_iff₀ (k i)).mpr (hl i))
  rw [le_div_iff₀ (k i),sub_mul,div_mul_cancel₀ _ (k i).ne']
  exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le

private lemma separate {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ n*a < m ∧ (m : ℝ) < n*b := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  let x := ((n:ℝ)+1)*a
  refine ⟨⌊x⌋₊+1,n+1,Nat.succ_pos _,Nat.succ_pos _,?_,?_⟩
  · push_cast
    exact Nat.lt_floor_add_one _
  · push_cast
    rw [div_lt_iff₀ (by positivity),mul_comm, mul_sub] at hn
    exact (add_le_add (Nat.floor_le (show 0 ≤ x by unfold x; positivity)) le_rfl).trans_lt
      (by unfold x; linarith)

lemma rank_unique (w : Space s → ℝ)
    (nn : ∀ X, 0 ≤ w X)
    (mono : ∀ X Y : Space s, X.grade = Y.grade →
      (∀ᶠ i in s.U, Fintype.card (X.basis i) ≤ Fintype.card (Y.basis i)) →
        w X ≤ w Y)
    (add : ∀ X Y : Space s, X.grade = Y.grade → w (X.bip Y) = w X + w Y)
    (cal : ∀ j, ∃ X : Space s, X.grade = j ∧ X.rank = 1 ∧ w X = 1)
    (X : Space s) : w X = X.rank := by
  have copies (Z : Space s) (n : ℕ) (hn : 0 < n) :
      ∃ U : Space s, U.grade = Z.grade ∧ U.rank = n*Z.rank ∧ w U = n*w Z := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨_,rfl,by simp,by simp⟩
    | succ n hn ih =>
      obtain ⟨U,j,r,e⟩ := ih
      refine ⟨U.bip Z,max_eq_right j.le,?_,?_⟩
      · rw [rank_bip j,r,Nat.cast_succ,add_mul,one_mul]
      · rw [add _ _ j,e,Nat.cast_succ,add_mul,one_mul]
  have compare (U V : Space s) (g : U.grade = V.grade) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (h : m * U.rank < n * V.rank) : m * w U ≤ n * w V := by
    obtain ⟨A,i,r,k⟩ := copies U m hm
    obtain ⟨B,j,u,l⟩ := copies V n hn
    rw [← r,← u] at h
    have ij : A.grade = B.grade := by rw [i,j,g]
    rw [← k,← l]
    exact mono A B ij ((eventually_card_lt ij h).mono fun _ e ↦ e.le)
  obtain ⟨Y,g,r,e⟩ := cal X.grade
  rcases lt_trichotomy (w X) X.rank with h|h|h
  · obtain ⟨m,n,hm,hn,a,b⟩ := separate (nn X) h
    have k := compare Y X g m n hm hn (by simpa [r] using b)
    rw [e,mul_one] at k
    exact (a.not_ge k).elim
  · exact h
  · obtain ⟨m,n,hm,hn,a,b⟩ := separate X.rank_nonneg h
    have k := compare X Y g.symm n m hn hm (by simpa [r] using a)
    rw [e,mul_one] at k
    exact (b.not_ge k).elim

end Space

end OAI.NumberTheory.Langlands.OC
