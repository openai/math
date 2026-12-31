module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Pad
public import OAI.NumberTheory.Langlands.Body.BodyEstimates
import Mathlib.Tactic.LinearCombination

/-! Calculus of good and soft bodies. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {P : Pad} {I J : Tags} {A B C : Pack P I}

theorem good_zero : Good (0 : Pack P I) :=
  Cheap.of_bdd 0 (fun _ _ => Body.err_zero.le)

theorem good_top : Good (⊤ : Pack P I) :=
  Cheap.of_bdd 0 (fun _ _ => Body.err_top.le)

theorem good_pack (R : Subpack P I) : Good (pack R) :=
  Cheap.of_bdd 0 (fun _ _ => (Body.err_subgroup _).le)

/-- Express goodness goal as cheap. -/
theorem Good.err (ha : Good A) :
    Cheap P.unit (fun n i => (A n i).err) := ha

theorem Good.add (ha : Good A) (hb : Good B) : Good (A+B) :=
  ((ha.err.mul 3).add (hb.err.mul 3)).of_le (fun _ _ => Body.err_add_le ..)

theorem Good.meet (ha : Good A) (hb : Good B) : Good (meet A B) :=
  ((ha.err.mul 9).add (hb.err.mul 9)).of_le (fun _ _ => Body.err_meet_le ..)

theorem Good.along (ha : Good A) (f : Route J I) : Good (along f A) := ha.err.along f

theorem Good.self (ha : Good A) : Similar A A := ha.err.add ha.err

namespace Similar

theorem gap (h : Similar A B) : Cheap P.unit (fun n i => (A n i).gap (B n i)) := h

theorem symm (h : Similar A B) : Similar B A :=
  h.gap.of_le (fun _ _ => (Body.gap_comm ..).le)

theorem left (h : Similar A B) : Good A :=
  h.gap.of_le (fun _ _ => Body.err_le_gap ..)

theorem right (h : Similar A B) : Good B := h.symm.left

theorem drift (h : Similar A B) :
    Cheap P.unit (fun n i => (A n i).drift (B n i)) :=
  h.gap.of_le (fun _ _ => Body.drift_le_gap ..)

theorem trans (h : Similar A B) (k : Similar B C) : Similar A C :=
  (h.gap.add k.gap).of_le (fun _ _ => Body.gap_triangle ..)

theorem along (h : Similar A B) (f : Route J I) : Similar (along f A) (along f B) :=
  h.gap.along f

theorem add {D : Pack P I} (h : Similar A B) (k : Similar C D) : Similar (A+C) (B+D) :=
  ((h.gap.add k.gap).mul 7).of_le (fun _ _ => Body.gap_add_le ..)

theorem meet {D : Pack P I} (h : Similar A B) (k : Similar C D) : Similar (meet A C) (meet B D) :=
  ((h.gap.add k.gap).mul 19).of_le (fun _ _ => Body.gap_meet_le ..)

/-- If A ≤ B and B drifts cheaply against A, they are similar. -/
theorem of_le (h : A ≤ B) (k : Cheap P.unit (fun n i => (B n i).drift (A n i))) :
    Similar A B := by
  refine (k.add k).of_le (fun n i => add_le_add ?_ le_rfl)
  rw [Body.drift, Body.drift, add_comm (A n i)]
  exact sub_le_sub_left (Body.vol_mono (h n i)) _

theorem sandwich (h : Similar A B) (hl : A ≤ C) (hr : C ≤ B) : Similar A C :=
  of_le hl (h.symm.drift.of_le (fun n i => Body.drift_mono (hr n i) _))

end Similar

theorem le_double (A : Pack P I) : A ≤ A + A := fun _ _ => Body.le_add_right ..

theorem inf_le_meet (A B : Pack P I) : A ⊓ B ≤ meet A B :=
  fun n i => inf_le_inf (le_double A n i) (le_double B n i)

theorem Good.double (ha : Good A) : Similar A (A+A) :=
  Similar.of_le (le_double A)
    ((ha.err.mul 3).of_le (fun _ _ => Body.drift_double_self _))

theorem pack_mono : Monotone (pack (P := P) (I := I)) :=
  fun _ _ h n i => (Body.subgroup_le_subgroup ..).mpr (h n i)

theorem pack_add_self (R : Subpack P I) : pack R + pack R = pack R :=
  funext fun _ => funext fun _ => Body.subgroup_add_self _

theorem add_le_pack {R : Subpack P I} (ha : A ≤ pack R) (hb : B ≤ pack R) :
    A+B ≤ pack R :=
  (add_le_add ha hb).trans (pack_add_self R).le

theorem meet_le_pack {R : Subpack P I} (ha : A ≤ pack R) : meet A B ≤ pack R :=
  le_trans (fun _ _ => Body.meet_le_left ..) (add_le_pack ha ha)

theorem soft_pack (R : Subpack P I) : Soft (pack R) := by
  intro k _
  refine ⟨_, (good_pack R).self, ?_⟩
  have h (j : ℕ) : j • pack R ≤ pack R := by
    induction j with
    | zero => rw [zero_smul]; exact fun _ _ => Body.nonneg _
    | succ j ih => rw [succ_nsmul]; exact add_le_pack ih le_rfl
  exact h k

namespace Soft

theorem good (ha : Soft A) : Good A := by
  obtain ⟨_, h, _⟩ := ha 1 (by decide)
  exact h.left

theorem along (ha : Soft A) (f : Route J I) : Soft (along f A) := by
  intro k hk
  obtain ⟨_, hs, hk⟩ := ha k hk
  exact ⟨_, hs.along f, fun n i => hk n (f n i)⟩

private theorem shrink_inf (ha : Soft A) (hb : Soft B) {k : ℕ} (hk : 0 < k) :
    ∃ C, Similar (meet A B) C ∧ k • C ≤ A ⊓ B := by
  obtain ⟨D, hd, kd⟩ := ha (k * 2) (by omega)
  obtain ⟨E, he, ke⟩ := hb (k * 2) (by omega)
  rw [mul_smul, two_smul] at kd ke
  refine ⟨_, hd.meet he, le_inf (le_trans ?_ kd) (le_trans ?_ ke)⟩
  · exact nsmul_le_nsmul_right (fun _ _ => Body.meet_le_left ..) _
  · exact nsmul_le_nsmul_right (fun _ _ => Body.meet_le_right ..) _

theorem similar_inf (ha : Soft A) (hb : Soft B) :
    Similar (meet A B) (A ⊓ B) := by
  obtain ⟨C, hc, k⟩ := shrink_inf ha hb (show 0 < 1 by decide)
  rw [one_smul] at k
  exact hc.trans (hc.symm.sandwich k (inf_le_meet A B))

theorem inf (ha : Soft A) (hb : Soft B) : Soft (A ⊓ B) := by
  intro k hk
  obtain ⟨_, hs, hk⟩ := shrink_inf ha hb hk
  exact ⟨_, (ha.similar_inf hb).symm.trans hs, hk⟩

end Soft

/-! Direct complement. -/

private theorem split_aux {W : Type} [AddCommGroup W] [Finite W]
    {c : ℝ} (hs : SplitCost W c) {A D : Body W} (ha : A ≤ D) :
    ∃ B ≤ D + D, A.meet B = 0 ∧
      B.err ≤ c + A.err + 5 * D.err ∧
      (A+B).gap D ≤ c + A.err + 8 * D.err := by
  obtain ⟨B, hb, hz, hv⟩ := hs A D
  have hz' : A.meet B = 0 := by
    apply le_antisymm _ (Body.nonneg _)
    rw [← hz]
    exact inf_le_inf le_rfl (add_le_add (B.le_add_right B) (B.le_add_right B))
  have hlo : D.vol ≤ c + A.err + (A.vol + B.vol) := by
    rw [Body.err, Body.drift]; linear_combination hv
  refine ⟨B, hb, hz', ?_, ?_⟩
  · have hi : A.vol + (B+B).vol ≤ D.vol + 5 * D.err := by
      apply (A.vol_add_meet_lower _).trans
      rw [hz, Body.vol_zero, add_zero]
      have h : A+(B+B) ≤ 5 • D := by
        apply (add_le_add ha (add_le_add hb hb)).trans
        exact le_of_eq (by abel)
      exact (Body.vol_mono h).trans (by simpa using D.vol_nsmul_le 5)
    rw [Body.err, Body.drift]
    linear_combination hi + hlo
  · have hi : (A+B+D).vol ≤ D.vol + 4 * D.err := by
      have h : A+B+D ≤ 4 • D := by
        apply (add_le_add (add_le_add ha hb) le_rfl).trans
        exact le_of_eq (by abel)
      exact (Body.vol_mono h).trans (by simpa using D.vol_nsmul_le 4)
    have h := A.vol_add_meet_lower B
    rw [hz', Body.vol_zero] at h
    rw [Body.gap, Body.drift, Body.drift, add_comm D]
    linear_combination 2 * hi + hlo + h

theorem Good.split (ha : Good A) (hb : Good B) (hab : A ≤ B) :
    ∃ C ≤ B+B, Good C ∧ Jordan.meet A C = 0 ∧ Similar (A+C) B := by
  obtain ⟨c, hs⟩ := P.split
  choose C hC hz herr hgap using fun n i => split_aux (hs n) (hab n i)
  exact ⟨C, hC,
    (((Cheap.const c).add ha.err).add (hb.err.mul 5)).of_le herr,
    funext fun n => funext (hz n),
    (((Cheap.const c).add ha.err).add (hb.err.mul 8)).of_le hgap⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
