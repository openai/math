module

public import OAI.NumberTheory.Langlands.Probe.MonadHigh.MonadLift
public import Mathlib.Logic.Function.Iterate
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Iterated orthogonality for monadic lifting

Test a prospective high part against a family of lows closed under
negative shifts, also after applying any power of the monad. These
vanishings suffice for monadic lifting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u v

open CategoryTheory Limits TriCat

variable {C : TriCat.{u}} {D : TriCat.{v}} {I : Type*}

/-- A family is closed under negative shift. -/
def HasLoops (Y : I → D) : Prop :=
  ∀ i : I, ∃ j : I, D.susp (Y j) (Y i)

/-- Iterated orthogonality condition. -/
def Tested (L : D ⥤ C) (R : C ⥤ D) (Y : I → D) (X : D) : Prop :=
  ∀ n : ℕ, ∀ i : I, ∀ f : ((L ⋙ R).obj)^[n] X ⟶ Y i, f = 0

namespace Tested

variable {L : D ⥤ C} {R : C ⥤ D} {Y : I → D} {X : D}

theorem orth (h : Tested L R Y X) (i : I) : ∀ f : X ⟶ Y i, f = 0 := h 0 i

theorem monad (h : Tested L R Y X) : Tested L R Y (R.obj (L.obj X)) :=
  fun n => h (n+1)

theorem of_iso (h : Tested L R Y X) {W : D} (e : X ≅ W) : Tested L R Y W := by
  intro n
  induction n generalizing X W with
  | zero =>
    intro i f
    change W ⟶ Y i at f
    change f = 0
    rw [← e.inv_hom_id_assoc f, h.orth i (e.hom ≫ f), comp_zero]
  | succ n ih => exact ih h.monad (R.mapIso (L.mapIso e))

theorem high (hl : Exact L) (hr : Exact R) (hy : HasLoops Y) :
    MonadHigh L R (Tested L R Y) where
  monad _ := monad
  susp := by
    intro X W s hx n
    induction n generalizing X W with
    | zero =>
      intro i
      obtain ⟨j, t⟩ := hy i
      exact (s.hom_zero t).mpr (hx.orth j)
    | succ n ih => exact ih ((s.map hl).map hr) hx.monad
  cone := by
    intro X V W e hx hv n
    induction n generalizing X V W with
    | zero =>
      intro i
      obtain ⟨j, t⟩ := hy i
      obtain ⟨_, s⟩ := D.exists_susp X
      exact (e.rot s).left (hv.orth i) ((s.hom_zero t).mpr (hx.orth j))
    | succ n ih => exact ih ((e.map hl).map hr) hx.monad hv.monad

end Tested

end OAI.NumberTheory.Langlands.Probe
