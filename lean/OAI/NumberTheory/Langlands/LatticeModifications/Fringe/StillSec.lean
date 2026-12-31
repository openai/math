module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Still
public import OAI.NumberTheory.Langlands.AG.QC.Move
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Fiberwise constancy for sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {k K : Type} [CommRing k] [Field K] [Algebra k K]
variable {X Y : Space k} {I : Interval (k := k) K} {f : X ⟶ Y}
variable {M : QC Y}

private theorem lift_values (I : Interval (k := k) K)
    (y : Y (CommAlgCat.of k K)) (g : Module.Dual (CommAlgCat.of k K) (M.obj y))
    (m : M.obj (Y.map I.ofK y)) :
    ∃ a, ∀ t e, I.atK t a = g (M.map (I.atK t) e m) := by
  induction m using (M.isBC I.ofK (show Y.map _ y = _ from rfl)).inductionOn with
  | mem n =>
    refine ⟨I.ofK (g n), fun t e => ?_⟩
    rw [QC.mapL_apply, M.map_map]
    change (I.ofK ≫ I.atK t) (g n) = _
    suffices ∀ (φ : CommAlgCat.of k K ⟶ CommAlgCat.of k K), φ = 𝟙 _ →
        ∀ h, φ (g n) = g (M.map φ h n) from this _ (I.base _) _
    rintro φ rfl _
    rw [M.map_id]; rfl
  | add a b ha hb =>
    obtain ⟨v,hv⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨v+w, fun t e => by rw [map_add, hv _ e, hw _ e, M.map_add', map_add]⟩
  | smul s a ha =>
    obtain ⟨v,hv⟩ := ha
    exact ⟨s*v, fun t e => by rw [map_mul, hv _ e, M.map_smul', map_smul]; rfl⟩

/-- Sections agree along fibers. -/
theorem Still.section_eq (h : Still I f) (s : ((QC.pull f).obj M).Sec)
    (x x' : X (CommAlgCat.of k K)) (e : f.app x = f.app x') :
    M.move e (s.eval x) = s.eval x' := by
  let : Field (CommAlgCat.of k K) := inferInstanceAs (Field K)
  let y := f.app x'
  erw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff (CommAlgCat.of k K) _).mp
  intro g
  erw [map_sub, sub_eq_zero]
  refine h y (fun a => g (M.move a.property (s.eval a.val))) ?_ ⟨x,e⟩ ⟨x',rfl⟩
  intro w
  obtain ⟨a,ha⟩ := lift_values I y g (M.move w.property (s.eval w.val))
  refine ⟨a, fun t => ?_⟩
  have eb : Y.map (I.atK t) (Y.map I.ofK y) = y := by
    rw [← Y.map_comp, I.base, Y.map_id]
  let z := readFiber I f y w t
  have ez : X.map (I.atK t) w.val = z.val := rfl
  erw [ha t eb, QC.map_move]
  have n := s.naturality (I.atK t) ez
  have d : Y.map (I.atK t) (f.app w.val) = f.app z.val :=
    (f.naturality _ _).symm
  change M.map _ d (s.eval w.val) = _ at n
  change _ = g (M.move z.property (s.eval z.val))
  erw [← n, QC.move_map]

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
