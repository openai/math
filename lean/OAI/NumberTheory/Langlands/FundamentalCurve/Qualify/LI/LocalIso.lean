module

public import OAI.Combinatorics.Langlands.ScalesGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Window transport by an integral iso
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith
open scoped Ac
open Filter

namespace LI

open Combinatorics.Langlands

variable {R : Arith} {P : PrimePlaces R}
variable (γ : ReturnGerm P) (A B : R.Bundle)
variable (e : IsoA A.obj B.obj) (b : ℝ)

def red (P : PrimePlaces R) (A B : R.Bundle) (e : IsoA A.obj B.obj)
    (b : ℝ) (i : PIndex P) : Mor (P.depthFam b A.obj i) (P.depthFam b B.obj i) :=
  (P.reduceDepth i.2.1 b).map e.hom

def mv : γ.Cut A b → γ.Cut B b :=
  γ.push (red P A B e b)

variable [GermSpecAPI]

theorem back (X : γ.Cut A b) : mv γ B A e.symm b (mv γ A B e b X) = X := by
  have r : (fun i => red P A B e b i ≫ₐ red P B A e.symm b i) =
      fun i => aid (P.depthFam b A.obj i) := by
    funext i
    exact ((P.reduceDepth i.2.1 b).iso e).hom_inv
  unfold mv
  rw [← (γ.depthValid A b).seq_push (γ.depthValid B b) _ (γ.depthValid A b), r]
  obtain ⟨U,rfl⟩ := γ.surjective_cutOf X
  rw [(γ.depthValid A b).push_cutOf (γ.depthValid A b)]
  simp only [Mor.aid_push]

theorem nonexp (X Y : γ.Cut A b) :
    gap (mv γ A B e b X) (mv γ A B e b Y) ≤ gap X Y :=
  ((γ.depthValid A b).gc (γ.depthValid B b) _).gap_l_le ..

theorem scales : ScalesGap 1 (mv γ A B e b) := by
  constructor
  intro X Y
  rw [mul_one]
  refine le_antisymm (nonexp ..) ?_
  simpa only [back] using nonexp γ B A e.symm b (mv γ A B e b X) (mv γ A B e b Y)

theorem bot : mv γ A B e b ⊥ = ⊥ :=
  le_bot_iff.mp (calc
    _ ≤ mv γ A B e b (mv γ B A e.symm b ⊥) := (scales ..).mono bot_le
    _ = _ := back γ B A e.symm b _)

theorem cylinder : γ.IsCylinder A B 1 (mv γ A B e) where
  bot b := bot ..
  top b := top_le_iff.mp (calc
    _ = mv γ A B e b (mv γ B A e.symm b ⊤) := (back γ B A e.symm b _).symm
    _ ≤ _ := (scales ..).mono le_top)
  sup _ _ := (scales ..).sup ..
  inf _ _ := (scales ..).inf ..
  rank {b} X := by
    simpa only [bot, (γ.depthValid B b).gap_bot, (γ.depthValid A b).gap_bot]
      using (scales γ A B e b).map_gap X ⊥
  project {b c} _ X := by
    unfold ReturnGerm.project mv
    rw [← (γ.depthValid A b).seq_push (γ.depthValid B b) _ (γ.depthValid B c),
      ← (γ.depthValid A b).seq_push (γ.depthValid A c) _ (γ.depthValid B c)]
    congr 2
    funext i
    exact (P.place i.2.1).slide_nat _ _ _ _ _

theorem bar_le (hg : γ.Good) (X : ℝ → A.Cut) (Y : ℝ → B.Cut)
    (h : ∀ n, (A.map B e.hom).push (X n) ≤ Y n) :
    mv γ A B e b (γ.bar A b X) ≤ γ.bar B b Y := by
  unfold mv ReturnGerm.bar ReturnGerm.specialize
  rw [(γ.depthValid A b).push_cutOf (γ.depthValid B b)]
  apply (γ.depthValid B b).cutOf_le
  filter_upwards [hg.eventually_spec] with i hi
  exact hi.push_sp_le' _ _ A B e.hom (h _)

theorem bar (hg : γ.Good) (X : ℝ → A.Cut) :
    mv γ A B e b (γ.bar A b X) =
      γ.bar B b (fun n => (A.map B e.hom).push (X n)) := by
  refine le_antisymm (bar_le γ A B e b hg _ _ (fun _ => le_rfl)) ?_
  let Y := fun n => (A.map B e.hom).push (X n)
  have h := bar_le γ B A e.symm b hg Y X (fun n => by
    dsimp only [Y]
    rw [← Mor.seq_push, ← Bundle.map_seq]
    change (A.map A (e.hom ≫ₐ e.inv)).push _ ≤ _
    rw [e.hom_inv, Bundle.map_aid, Mor.aid_push])
  exact (back γ B A e.symm b (γ.bar B b Y)).symm.trans_le
    ((scales γ A B e b).mono h)

end LI
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
