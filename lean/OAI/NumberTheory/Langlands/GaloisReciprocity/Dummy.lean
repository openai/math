module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Charged
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Placeholder data for installing components of surfaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static}

/-- Always available zero fee. -/
def Fee.free (X : Screen S) : Fee X where
  total := 0
  degree _ := 0
  nonpos _ := le_rfl
  degree_push _ _ := rfl
  static _ := by simp

/-- Static inclusion. -/
def Screen.display (X : Screen S) : Beam S.screen X where
  cut := X.st
  monotone {_} := (X.stHom _).monotone
  bound _ := ⟨X.rank, X.rank_nonneg, fun x y _ ↦ by rw [X.rk_st, X.rk_st, mul_sub]⟩
  cut_push := X.st_push
  cut_st _ := rfl
  cut_box _ _ _ := by rw [X.st_inf, ← X.st_push, ← X.st_push]; rfl
  cut_hull _ _ _ := by rw [X.st_sup, ← X.st_push, ← X.st_push]; rfl

theorem Fee.free_charges_display {ι : Type*} [Fintype ι] (X : ι → Screen S) (w : ι → ℝ) :
    (Fee.free S.screen).Charges (fun i ↦ (X i).display) w := by
  intro A x y
  have hg (i : ι) : (X i).display.gain x y = 0 := by
    exact sub_eq_zero.mpr (congrArg rk ((X i).st_inf x y).symm)
  simp [hg, Fee.free, Fee.bill]

local instance : Ranked Unit where
  rk _ := 0
  rk_strictMono _ _ h := False.elim ((ne_of_lt h) rfl)
  rk_sup_add_rk_inf _ _ := rfl

local instance : CutOK Unit where
  rk_bot := rfl
  complete := by
    suffices ∀ α : Type, ∀ [t : UniformSpace α] [Finite α] (s : Set α), IsComplete s from
      fun _ _ ↦ @this Unit (Ranked.metricSpace Unit).toUniformSpace _ _
    exact fun _ _ _ _ ↦ (Set.toFinite _).isCompact.isComplete

/-- Empty screen. -/
def Screen.blank (S : Static) : Screen S where
  rank := 0
  rank_spec := .inl rfl
  Cut _ := Unit
  rk_top _ := rfl
  push _ _ := ()
  push_refl _ := rfl
  push_trans _ _ _ := rfl
  rk_push _ _ := rfl
  push_top _ := rfl
  push_bot _ := rfl
  push_inf _ _ _ := rfl
  push_sup _ _ _ := rfl
  st _ := ()
  rk_st _ := (zero_mul _).symm
  st_top := rfl
  st_bot := rfl
  st_inf _ _ := rfl
  st_sup _ _ := rfl
  st_push _ _ := rfl
  indep _ _ _ := (zero_mul _).symm

/-- Forget all data. -/
def Beam.blank (X : Screen S) : Beam X (.blank S) where
  cut _ := ()
  monotone _ := le_rfl
  bound _ := ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
  cut_push _ _ := rfl
  cut_st _ := rfl
  cut_box _ _ _ := rfl
  cut_hull _ _ _ := rfl

/-- Empty sight. -/
def Sight.empty (X Y : Screen S) : Sight X Y := ⟨_, .blank X, .blank Y⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
