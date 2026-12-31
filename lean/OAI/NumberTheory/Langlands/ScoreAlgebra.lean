module

public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Arithmetic of scores

Addition of scores is commutative but not necessarily associative.
The grid realization gives us a short way to prove identities in two
scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- To show a two-score identity, we may represent both on their pair grid
and compare results pointwise. -/
theorem Grid.Realizes.eq_of {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω L}
    {F G : Score L} {f g : Ω → ℝ} (rf : D.Realizes F f) (rg : D.Realizes G g)
    (h : ∀ x, f x = g x) : F = G := (rf.eq_iff rg).mpr (.of_forall h)

namespace Score

variable [CutOK L] (F G : Score L)

instance : AddCommMagma (Score L) where
  add_comm F G := by
    have rf := F.realizes_fst G
    have rg := F.realizes_snd G
    exact (rf.add rg).eq_of (rg.add rf) (fun _ => add_comm ..)

instance : AddZeroClass (Score L) where
  add_zero F := (F.realizes.add F.grid.realizes_zero).eq_of F.realizes (fun _ => add_zero _)
  zero_add F := (F.grid.realizes_zero.add F.realizes).eq_of F.realizes (fun _ => zero_add _)

instance : AddLeftMono (Score L) := by
  constructor
  intro F G H h
  change F + G ≤ F + H
  refine le_iff_gt.mpr fun t => ?_
  rw [gt_add, gt_add]
  exact iSup₂_mono fun p _ => inf_le_inf le_rfl (h _)

instance : AddRightMono (Score L) := by
  constructor
  intro F G H h
  change G + F ≤ H + F
  rw [add_comm G, add_comm H]
  exact add_le_add_right h _

@[simp] theorem scale_zero : F.scale 0 = 0 :=
  (F.realizes.scale le_rfl).eq_of F.grid.realizes_zero (fun _ => zero_mul _)

@[simp] theorem scale_one : F.scale 1 = F :=
  (F.realizes.scale zero_le_one).eq_of F.realizes (fun _ => one_mul _)

@[simp] theorem zero_scale (a : ℝ) : (0 : Score L).scale a = 0 := by
  have r := (0 : Score L).grid.realizes_zero
  exact (r.scale_max _).eq_of r (fun _ => mul_zero _)

theorem scale_max_zero (a : ℝ) : F.scale (max a 0) = F.scale a :=
  (F.realizes.scale (le_max_right _ _)).eq_of (F.realizes.scale_max _) (fun _ => rfl)

theorem scale_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F.scale (a + b) = F.scale a + F.scale b :=
  (F.realizes.scale (add_nonneg ha hb)).eq_of
    ((F.realizes.scale ha).add (F.realizes.scale hb)) (fun _ => add_mul ..)

theorem add_scale (a : ℝ) : (F + G).scale a = F.scale a + G.scale a := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact ((rf.add rg).scale_max _).eq_of ((rf.scale_max _).add (rg.scale_max _))
    (fun _ => mul_add ..)

theorem scale_scale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (F.scale a).scale b = F.scale (b * a) :=
  ((F.realizes.scale ha).scale hb).eq_of (F.realizes.scale (mul_nonneg hb ha))
    (fun _ => (mul_assoc ..).symm)

theorem scale_mono {F G : Score L} (h : F ≤ G) (a : ℝ) :
    F.scale a ≤ G.scale a := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.le_iff rg] at h
  rw [(rf.scale_max a).le_iff (rg.scale_max a)]
  filter_upwards [h] using fun _ hp => mul_le_mul_of_nonneg_left hp (le_max_right _ _)

theorem addConst_eq_add (a : ℝ) : F.addConst a = F + constant a :=
  (F.realizes.addConst a).eq_of (F.realizes.add (F.grid.realizes_constant _)) (fun _ => rfl)

@[simp] theorem addConst_zero : F.addConst 0 = F :=
  (F.realizes.addConst 0).eq_of F.realizes (fun _ => add_zero _)

theorem addConst_addConst (a b : ℝ) :
    (F.addConst a).addConst b = F.addConst (a + b) :=
  ((F.realizes.addConst a).addConst b).eq_of (F.realizes.addConst _) (fun _ => add_assoc ..)

theorem add_addConst (a : ℝ) :
    F + G.addConst a = (F + G).addConst a := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact (rf.add (rg.addConst _)).eq_of ((rf.add rg).addConst _) (fun _ => (add_assoc ..).symm)

end OAI.NumberTheory.Langlands.Score
