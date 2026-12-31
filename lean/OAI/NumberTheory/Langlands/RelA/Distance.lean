module

public import OAI.NumberTheory.Langlands.RelA.Rank
public import OAI.NumberTheory.Langlands.Length.SbDist
import Mathlib.Tactic.Linarith

/-!
# Distance and composition estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace RelA

variable (ℓ : Length C ℝ) (R R' : RelA X Y)

@[simp] theorem dist₁_self : R.dist₁ ℓ R = 0 := ℓ.sbDist_self _
theorem dist₁_comm : R.dist₁ ℓ R' = R'.dist₁ ℓ R := ℓ.sbDist_comm ..
theorem dist₁_nonneg : 0 ≤ R.dist₁ ℓ R' := ℓ.sbDist_nonneg ..

theorem dist₁_triangle (R'' : RelA X Y) :
    R.dist₁ ℓ R'' ≤ R.dist₁ ℓ R' + R'.dist₁ ℓ R'' := ℓ.sbDist_triangle ..

theorem dist₁_of_le {R R' : RelA X Y} (h : R ≤ R') :
    R.dist₁ ℓ R' = ℓ.sb R'.sb - ℓ.sb R.sb := ℓ.sbDist_of_le (sb_le.mpr h)

theorem dist₁_eq :
    R.dist₁ ℓ R' = ℓ.sb R.sb + ℓ.sb R'.sb - 2 * ℓ.sb (R ⊓ R').sb := ℓ.sbDist_eq ..

theorem rank_dist₁ : |R.rank ℓ - R'.rank ℓ| ≤ R.dist₁ ℓ R' := by
  have h₁ := rank_of_le ℓ (show R ⊓ R' ≤ R from inf_le_left)
  have h₂ := rank_of_le ℓ (show R ⊓ R' ≤ R' from inf_le_right)
  rw [dist₁_eq]
  rw [abs_le] at *
  constructor <;> linarith

theorem defect_dist₁ : |R.defect ℓ - R'.defect ℓ| ≤ 2 * R.dist₁ ℓ R' := by
  rw [abs_le, defect, defect]
  constructor <;> linarith [abs_le.mp (R.rank_dist₁ ℓ R')]

theorem defect_le : R.defect ℓ ≤ R'.defect ℓ + 2 * R.dist₁ ℓ R' := by
  linarith [abs_le.mp (R.defect_dist₁ ℓ R')]

@[simp] theorem dist₁_flip : R.flip.dist₁ ℓ R'.flip = R.dist₁ ℓ R' := by
  rw [dist₁_eq, dist₁_eq, ← flip_inf, len_flip, len_flip, len_flip]

open bip

theorem sbDist_push_left (A : Sb X) :
    ℓ.sbDist (R.push A) (R'.push A) ≤ R.dist₁ ℓ R' := by
  rw [push_eq, push_eq]
  exact (ℓ.sbDist_push ..).trans (ℓ.sbDist_inf_left ..)

theorem sbDist_push_right (A A' : Sb X) :
    ℓ.sbDist (R.push A) (R.push A') ≤ ℓ.sbDist A A' := by
  rw [push_eq, push_eq]
  exact (ℓ.sbDist_push ..).trans ((ℓ.sbDist_inf_right ..).trans (ℓ.sbDist_pull ..))

theorem sbDist_push (A A' : Sb X) :
    ℓ.sbDist (R.push A) (R'.push A') ≤ R.dist₁ ℓ R' + ℓ.sbDist A A' :=
  (ℓ.sbDist_triangle _ (R'.push A) _).trans
    (add_le_add (R.sbDist_push_left ..) (R'.sbDist_push_right ..))

theorem dist₁_seq_left (S : RelA Y Z) :
    (R ≫ᵣ S).dist₁ ℓ (R' ≫ᵣ S) ≤ R.dist₁ ℓ R' := by
  rw [dist₁, sb_seq, sb_seq]
  exact sbDist_push_right ..

theorem dist₁_seq_right (S S' : RelA Y Z) :
    (R ≫ᵣ S).dist₁ ℓ (R ≫ᵣ S') ≤ S.dist₁ ℓ S' := by
  rw [← dist₁_flip, flip_seq, flip_seq, ← dist₁_flip ℓ S]
  exact dist₁_seq_left ..

theorem dist₁_seq (S S' : RelA Y Z) :
    (R ≫ᵣ S).dist₁ ℓ (R' ≫ᵣ S') ≤ R.dist₁ ℓ R' + S.dist₁ ℓ S' :=
  (dist₁_triangle _ _ (R' ≫ᵣ S) _).trans
    (add_le_add (dist₁_seq_left ..) (dist₁_seq_right ..))

@[simp] theorem len_asRel (f : Mor X Y) : ℓ.sb f.asRel.sb = ℓ X := by
  rw [len_eq_dom, dom_asRel, mulVal_asRel, Length.sb_bot, Length.sb_top, add_zero]

@[simp] theorem len_refl : ℓ.sb (refl X).sb = ℓ X := by rw [← aid_asRel]; exact len_asRel ..

@[simp] theorem mulVal_inf : (R ⊓ R').mulVal = R.mulVal ⊓ R'.mulVal := rfl
@[simp] theorem ker_inf : (R ⊓ R').ker = R.ker ⊓ R'.ker := rfl

theorem dist₁_asRel (f : Mor X Y) :
    R.dist₁ ℓ f.asRel = ℓ.sb R.sb + ℓ X - 2 * ℓ.sb (R ⊓ f.asRel).dom := by
  rw [dist₁_eq, len_asRel, len_eq_dom _ (_ ⊓ _)]
  simp

theorem dist₁_asRel_asRel (f g : Mor X Y) :
    f.asRel.dist₁ ℓ g.asRel = 2 * ℓ.rk (f - g) := by
  have : (f.asRel ⊓ g.asRel).dom = (f - g).ker := by
    ext
    simp [mem_dom, sub_eq_zero]
    exact eq_comm
  rw [dist₁_asRel, len_asRel, this]
  linarith [ℓ.ker_add_rk (f - g)]

@[simp] theorem range_seq_flip : (R ≫ᵣ R.flip).range = R.dom := by
  rw [range_seq, ← dom_flip, push_dom, range_flip]

@[simp] theorem ker_seq_flip : (R ≫ᵣ R.flip).ker = R.ker := by
  rw [ker_seq, pull, push_ker, mulVal_flip]

theorem dist₁_seq_flip :
    (R ≫ᵣ R.flip).dist₁ ℓ (refl X) = ℓ X - R.rank ℓ := by
  have : ((R ≫ᵣ R.flip) ⊓ (aid X).asRel).dom = R.dom := by
    ext
    simp [mem_dom, seq_flip_rel]
  rw [← aid_asRel, dist₁_asRel, this, len_eq_range, range_seq_flip,
    ker_seq_flip, rank_eq_dom]
  linarith

theorem dist₁_seq_flip_le :
    (R ≫ᵣ R.flip).dist₁ ℓ (refl X) ≤ R.defect ℓ := by
  rw [dist₁_seq_flip]
  exact R.src_le_defect ℓ

theorem sbDist_pull_push (A : Sb X) :
    ℓ.sbDist (R.pull (R.push A)) A ≤ R.defect ℓ := by
  simpa only [seq_push, refl_push, pull] using
    ((R ≫ᵣ R.flip).sbDist_push_left ℓ (refl X) A).trans (R.dist₁_seq_flip_le ℓ)

theorem cancel_left (S : RelA Y Z) (T : RelA X Z) :
    S.dist₁ ℓ (R.flip ≫ᵣ T) ≤ R.defect ℓ + T.dist₁ ℓ (R ≫ᵣ S) := by
  have h : (R.flip ≫ᵣ R).dist₁ ℓ (refl Y) ≤ R.defect ℓ := by
    simpa using R.flip.dist₁_seq_flip_le ℓ
  refine (S.dist₁_triangle ℓ (R.flip ≫ᵣ R ≫ᵣ S) _).trans (add_le_add ?_ ?_)
  · rw [dist₁_comm]
    exact (by simpa using (R.flip ≫ᵣ R).dist₁_seq_left ℓ (refl Y) S :
      _ ≤ (R.flip ≫ᵣ R).dist₁ ℓ (refl Y)).trans h
  · rw [dist₁_comm]
    exact dist₁_seq_right ..

theorem cancel_right (S : RelA Y Z) (T : RelA X Z) :
    R.dist₁ ℓ (T ≫ᵣ S.flip) ≤ S.defect ℓ + T.dist₁ ℓ (R ≫ᵣ S) := by
  rw [← dist₁_flip, flip_seq, ← defect_flip, ← dist₁_flip ℓ T, flip_seq]
  exact cancel_left ..

theorem dist₁_le_of_le {R S : RelA X Y} (h : R ≤ S) :
    R.dist₁ ℓ S ≤ (ℓ X - ℓ.sb R.dom) + S.defect ℓ := by
  rw [dist₁_of_le ℓ h, len_eq_dom, len_eq_dom ℓ R]
  linarith [ℓ.sb_le S.dom, ℓ.sb_nonneg R.mulVal, S.mulVal_le_defect ℓ]

theorem defect_le_of_le {R S : RelA X Y} (h : R ≤ S) :
    R.defect ℓ ≤ S.defect ℓ + 2 * (ℓ X - ℓ.sb R.dom) := by
  simp only [defect, rank_eq_dom]
  linarith [ℓ.sb_le S.dom, ℓ.sb_mono (ker_mono h)]

theorem dist₁_sup_left (S : RelA X Y) : (R ⊔ S).dist₁ ℓ (R' ⊔ S) ≤ R.dist₁ ℓ R' := by
  rw [dist₁, sb_sup, sb_sup]
  exact ℓ.sbDist_sup_left ..

theorem dist₁_inf_left (S : RelA X Y) : (R ⊓ S).dist₁ ℓ (R' ⊓ S) ≤ R.dist₁ ℓ R' :=
  ℓ.sbDist_inf_left R.sb R'.sb S.sb

end RelA

end OAI.NumberTheory.Langlands
