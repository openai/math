module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Translation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Closing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingTurn
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.HaloExists
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Mild.HaloUnique

/-!
# # Rotation runs and narrowness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {r : S.Rotor}

lemma wheel_even : (wheel r).Even where
  pass _ _ _ _ _ a y h := by
    obtain ⟨c,halo⟩ := r.halo_exists a
    exact ⟨c,halo,halo.matrix.trans (Eq.symm h)⟩
  back _ _ _ _ _ c x h := by
    obtain ⟨a,halo⟩ := r.symm.halo_exists c
    exact ⟨a,halo.matrix.trans ((congrArg _ h).trans (r.matrix_left ..))⟩
  lands {b x y} h := by
    change y = _ at h
    subst y
    exact ((r.matrix ⊤).naturality b.red x).symm

variable [ClearSky R]

lemma wheel_narrow (m : r.Mild) (T : Trait r.dst) : Narrow (wheel r).current T :=
  Tow.Closing.narrow (Tow.closing_one (fun _ _ _ _ h k => Eq.trans h (Eq.symm k)))
    (fun _ _ _ _ _ _ _ _ h k _ => m.halo_unique h k)

lemma wheel_runs {A : Ordnance S} {B : Ordnance r.dst} (m : r.Match A B)
    {O : Layer S} (M : Model O A.T) {n : ℕ} (le : (n : ℕ∞) ≤ O.level) :
    Runs (wheel r).current (m.aspect M le) := by
  apply translate wheel_even
  intro _ u x h
  use (r.matrix ⊤).app x, rfl
  change (r.matrix n).app ((S.forget le).app (O.base.app (M.map.app u))) = _
  rw [show O.base.app (M.map.app u) = _ from h,forget_forget]
  exact r.matrix_forget ..
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
