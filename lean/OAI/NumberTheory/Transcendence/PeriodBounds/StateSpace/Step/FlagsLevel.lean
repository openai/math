module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Flag
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsMeshGluing
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Generators

/-!
# The shear across blocks

Use the literal rounded shear as implementation, so we can invoke
the finite triangular grading theorem directly on capped representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Level

open Cube DigitBand
variable [Digit] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (i : κ) (j : ι) (c : ℝ)

local notation "neij" => (Sum.inr_ne_inl (a := j) (b := i))

lemma batch :
    let g := Matrix.transvection (Sum.inr i) (Sum.inl j) c
    |g.det| = 1 ∧ BatchCode g (twill neij c) := by
  obtain ⟨K,k⟩ := twill_codes (ι ⊕ κ) |c|
  obtain ⟨L,l⟩ := (Cube.implement (ι ⊕ κ) K).exists
  obtain ⟨h,s,q⟩ := k neij le_rfl
  exact ⟨h,L,fun n => l h (q n c (by simpa using (mesh_pos n).le))⟩

lemma triangular (n) : Triangular (byCol n) (byCol n) (twill neij c n).symm id id := by
  refine ⟨fun q => -Pi.single i (round (c * (q j).val)), fun q k => ?_⟩
  rw [← Equiv.eq_symm_apply, Equiv.symm_apply_eq, twill_apply]
  funext e
  rw [Pi.add_apply]
  rcases e with l|r
  · rw [Pi.single_eq_of_ne (by simp), add_zero]; rfl
  · change k r = (k r + -(Pi.single i _ : box κ n) r) + _
    by_cases h : r = i
    · subst r; erw [Pi.single_eq_same, Pi.single_eq_same, add_assoc, neg_add_cancel, add_zero]
    · erw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by simpa), neg_zero, add_zero, add_zero]

open Matrix (fromBlocks)

variable [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [GradeFacts] [ActionFacts]
variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

def Quiet (A : Arena) (t : Therm) (b : Matrix κ ι ℝ) : Prop :=
  ∀ x : StateSpace A t (ι ⊕ κ),
    let y := x.act (fromBlocks 1 0 b 1)
    y.gradeQ = x.gradeQ ∧ y.gradeK = x.gradeK

lemma single : Quiet A t (Matrix.single i j c) := by
  intro x
  have g : fromBlocks 1 0 (Matrix.single i j c) 1 = Matrix.transvection (Sum.inr i) (Sum.inl j) c := by
    ext (_|_) (_|_) <;> simp [Matrix.transvection, Matrix.single, Matrix.one_apply]
  rw [g]
  have h := AmbientSpace.holds_rho (lives x)
  have p := Spinning.holds_act (batch i j c).1 (batch i j c).2 h
  have q (n : ℕ) : GoodChart (byCol (ι := ι) (κ := κ) n) :=
    GoodChart.of_addEquiv (radial n).divide
  dsimp only
  constructor
  · apply ext; rw [val_gradeQ, val_gradeQ]
    refine p.gradeQ.unique (h.gradeQ.congr (.of_forall fun n => ?_))
    exact ((Arena.gradeQ_section (q n) (byCol n) (twill neij c n) (.refl _) (.refl _) (triangular i j c n)
      (caps_restrict _ x)).trans (run_id _)).symm
  · apply ext; rw [val_gradeK, val_gradeK]
    refine p.gradeK.unique (h.gradeK.congr (.of_forall fun n => ?_))
    exact ((Arena.gradeK_section (q n) (byCol n) (twill neij c n) (.refl _) (.refl _) (triangular i j c n)
      (caps_restrict _ x)).trans (run_id _)).symm

open Matrix

lemma quiet (b : Matrix κ ι ℝ) : Quiet A t b := by
  have d (p : Matrix κ ι ℝ) : (fromBlocks 1 0 p 1).det ≠ 0 := by simp
  refine Matrix.induction_on' b ?_ ?_ (fun i j c => single i j c)
  · intro x; simp [act_one]
  · intro p q hp hq x
    have e : (fromBlocks 1 0 (p + q) 1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
        = fromBlocks (1 : Matrix ι ι ℝ) 0 p (1 : Matrix κ κ ℝ) * fromBlocks 1 0 q 1 := by
      simp [fromBlocks_multiply]
    rw [e, act_mul (d p) (d q)]
    exact ⟨(hp _).1.trans (hq x).1, (hp _).2.trans (hq x).2⟩

lemma both [CodeFacts] [TensorFacts]
    {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (b : Matrix κ ι ℝ) (x : StateSpace A t (ι ⊕ κ)) :
    (x.act (fromBlocks g 0 b h)).gradeQ = x.gradeQ.act g ∧
      (x.act (fromBlocks g 0 b h)).gradeK = x.gradeK.act h := by
  have e : fromBlocks g 0 b h = fromBlocks 1 0 (b * g⁻¹) 1 * fromBlocks g 0 0 h := by
    simp [fromBlocks_multiply, Matrix.mul_assoc, nonsing_inv_mul _ hg.isUnit]
  have a := MeshGluing.grades hg hh x
  have u := quiet (b * g⁻¹) (x.act (fromBlocks g 0 0 h))
  rw [e, act_mul]
  · exact ⟨u.1.trans a.1, u.2.trans a.2⟩
  all_goals simp [hg, hh]

end Level

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
