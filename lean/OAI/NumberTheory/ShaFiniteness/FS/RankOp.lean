module

public import OAI.NumberTheory.ShaFiniteness.Op.Inverse

/-!
# Spectator rank lemmas
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Op

open OAI.NumberTheory.RankCircuits NSA Growth
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] {A B : Op S K G}

private theorem ratio (A : Op S K G) :
    0 ≤ (A.rawRank : ℝˢ) / hcard S ∧ (A.rawRank : ℝˢ) / hcard S ≤ 1 := by
  standardize
  constructor
  · positivity
  rw [Nat.card_eq_fintype_card]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Matrix.rank_le_card_width _

theorem rank_hasSt (A : Op S K G) :
    HasSt ((A.rawRank : ℝˢ) / hcard S) A.rank := by
  apply has_sts
  rcases ratio A with ⟨h,k⟩
  trop

theorem rank_nonneg (A : Op S K G) : 0 ≤ A.rank :=
  (HasSt.zero.le A.rank_hasSt).mpr (.of_le (ratio A).1)

theorem rank_le_one (A : Op S K G) : A.rank ≤ 1 :=
  (A.rank_hasSt.le HasSt.one).mpr (.of_le (ratio A).2)

@[simp] theorem rank_one [Nonempty S] : (1 : Op S K G).rank = 1 :=
  pure_one.rank_one isUnit_one

theorem rank_mono (h : A.rawRank ≤ B.rawRank) : A.rank ≤ B.rank := by
  apply (A.rank_hasSt.le B.rank_hasSt).mpr
  apply AlmostLE.of_le
  standardize with h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)


theorem Pure.rank_mul_le_left (h : A.Pure) (k : B.Pure) : (A*B).rank ≤ A.rank := by
  apply rank_mono
  have e := h.matrix_mul k
  standardize with e
  rw [e]
  exact Matrix.rank_mul_le_left ..

theorem Pure.rank_mul_le_right (h : A.Pure) (k : B.Pure) : (A*B).rank ≤ B.rank := by
  apply rank_mono
  have e := h.matrix_mul k
  standardize with e
  rw [e]
  exact Matrix.rank_mul_le_right ..

theorem rawRank_mask (f : IPred S) :
    (mask f : Op S K G).rawRank = ★(Nat.card {i // f i}) := by
  standardize
  classical
  let M := Matrix.diagonal (fun i => if f i then (1 : K) else 0)
  apply Eq.trans (b := M.rank)
  · congr 1
    ext i j
    simp [M, Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · simp [M, Matrix.rank_diagonal, Nat.card_eq_fintype_card]

theorem mask_rank_add (f g : IPred S) (h : mask f * (mask g : Op S K G) = 0) :
    (mask f + (mask g : Op S K G)).rank = (mask f : Op S K G).rank + (mask g : Op S K G).rank := by
  apply (rank_hasSt _).unique
  suffices ((mask f + (mask g : Op S K G)).rawRank : ℝˢ) =
      ((mask f : Op S K G).rawRank : ℝˢ) + ((mask g : Op S K G).rawRank : ℝˢ) by
    rw [this,add_div]; exact (rank_hasSt _).add (rank_hasSt _)

  have hfg : ∀ i, i ∈ f → i ∈ g → False := by
    intro i hi hj
    standardize with h hi hj
    have := congrArg (fun M => M i i) h
    simp [hi,hj] at this
  have he : mask f + (mask g : Op S K G) = mask (S := S) ★(fun i => f i ∨ g i) := by
    standardize with hfg
    rw [Matrix.diagonal_add]
    congr 1; funext i
    by_cases hi : f i
    · have : ¬ g i := hfg i hi
      simp [hi,this]
    · split_ifs <;> simp_all
  rw [he, rawRank_mask, rawRank_mask, rawRank_mask]
  have : HFinite S := inferInstance
  standardize with hfg this
  classical
  let := Fintype.ofFinite S
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_subtype_or_disjoint f g
    (fun _ h k i hi => hfg i (h i hi) (k i hi))

end OAI.NumberTheory.ShaFiniteness.Op
