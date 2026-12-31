module

public import OAI.NumberTheory.Langlands.Recording.Console.Jack
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Elementary motion estimates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]

section
variable [QLinear C] {A B D : Room I C}

@[simp] theorem chain_smul (q : ℚ) (f : A.Arr B) (g : B.Arr D) :
    f ≫ₛ (q • g) = q • (f ≫ₛ g) :=
  funext fun _ => funext fun _ => Mor.seq_qsmul ..

@[simp] theorem smul_chain (q : ℚ) (f : A.Arr B) (g : B.Arr D) :
    (q • f) ≫ₛ g = q • (f ≫ₛ g) :=
  funext fun _ => funext fun _ => Mor.qsmul_seq ..

theorem Local.smul {f : A.End} (h : Local f) (q : ℚ) : Local (q • f) := by
  obtain ⟨l,rfl⟩ := h
  exact ⟨q • l, funext fun i => funext fun j => ((tRight (A.right j)).map_qsmul q (l i)).symm⟩

theorem scroll (A : Room I C) {q : ℚ} (h : q ≠ 0) :
    Back (q • A.id) (q⁻¹ • A.id) := by constructor <;> simp [smul_smul,h]
end

structure Play [Abel C] [Measured C] (m : Motion I C) (L δ : ℝ) (A : Room I C) : Prop where
  good : m.Good L δ
  pos : A.Pos

namespace Play

open CategoryTheory.Langlands

variable [Abel C] [Measured C]
    {m : Motion I C} {L δ : ℝ}
    {A : Room I C} (z : Play m L δ A)
include z

theorem twice : Play m L δ A.twice :=
  ⟨z.good, fun i => by simpa [Room.twice] using add_pos (z.pos.1 i) (z.pos.1 i), z.pos.2⟩

theorem triangle {f g : A.End} (hf : A.Auto f) (hg : A.Auto g) :
    m.cost _ (f ≫ₛ g) ≤ m.cost _ f + m.cost _ g := z.good.triangle _ _ _ z.pos hf hg

theorem nonneg (f : A.End) : 0 ≤ m.shear _ f :=
  z.good.nonneg _ _ z.twice.pos (auto_shear f)

theorem add (f g : A.End) : m.shear _ (f + g) ≤ m.shear _ f + m.shear _ g := by
  unfold Motion.shear
  rw [add_comm f g, ← shear_chain]
  exact z.twice.triangle (auto_shear _) (auto_shear _)

/-- Covariance by left and right factor simultaneously. -/
theorem change {a b c d : A.End} (h : Back a c) (l : Back b d) (f : A.End) :
    m.shear _ (b ≫ₛ f ≫ₛ c) ≤ m.cost _ (diag a b) + (m.shear _ f + m.cost _ (diag c d)) := by
  unfold Motion.shear
  rw [sandwich h l]
  have v := h.diag l
  exact (z.twice.triangle v.auto (auto_chain (auto_shear f) v.symm.auto)).trans
    (by gcongr; exact z.twice.triangle (auto_shear f) v.symm.auto)

variable [TensorMeasured C]

theorem quiet {f : A.End} (hf : A.Auto f) (lf : Local f) :
    m.cost _ f = 0 := by
  obtain ⟨l,rfl⟩ := lf
  exact z.good.cost_left _ l z.pos fun i =>
    ((tRight_scales _).faithful (z.pos.2 i)).of_map_isIso (hf i i)

theorem left {f : A.End} (lf : Local f) : m.shear _ f = 0 :=
  z.twice.quiet (auto_shear _) lf.shear

theorem zero : m.shear A 0 = 0 := z.left Local.zero

theorem pre {a b : A.End} (h : Back a b) (la : Local a) (lb : Local b) (f : A.End) :
    m.shear _ (a ≫ₛ f) ≤ m.shear _ f := by
  have k := Back.id A
  have d := k.diag h
  simpa only [chain_id,z.twice.quiet d.auto ((Local.id _).diag la),
    z.twice.quiet d.symm.auto ((Local.id _).diag lb), zero_add, add_zero] using z.change k h f

theorem post {a b : A.End} (h : Back a b) (la : Local a) (lb : Local b) (f : A.End) :
    m.shear _ (f ≫ₛ a) ≤ m.shear _ f := by
  have k := Back.id A
  have d := h.symm.diag k
  simpa only [id_chain,z.twice.quiet d.auto (lb.diag (Local.id _)),
    z.twice.quiet d.symm.auto (la.diag (Local.id _)), zero_add, add_zero] using z.change h.symm k f

theorem sum {J : Type} (s : Finset J) (f : J → A.End) :
    m.shear _ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, m.shear _ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (z.add ..).trans (by gcongr)

variable [QLinear C]

theorem smul (q : ℚ) (f : A.End) : m.shear _ (q • f) ≤ m.shear _ f := by
  by_cases h : q = 0
  · rw [h, zero_smul,z.zero]
    exact z.nonneg _
  · simpa only [smul_chain,id_chain] using
      z.pre (scroll A h) ((Local.id A).smul _) ((Local.id A).smul _) f

theorem neg (f : A.End) : m.shear _ (-f) = m.shear _ f := by
  apply le_antisymm
  · simpa using z.smul (-1) f
  · simpa using z.smul (-1) (-f)

theorem sub (f g : A.End) : m.shear _ (f - g) ≤ m.shear _ f + m.shear _ g := by
  simpa only [sub_eq_add_neg,z.neg] using z.add f (-g)

end Play

end OAI.NumberTheory.Langlands.Recording.Console
