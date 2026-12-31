module

public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesPair
public import OAI.NumberTheory.Langlands.AG.Ample
public import OAI.NumberTheory.Langlands.AG.UniversalRadicial

import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-!
# Incidence Plücker line

The first new step's hyperplane suffices on a two-step crossing.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E]

namespace chain.panel

noncomputable abbrev stripe (s : Step n E) : QC.Line (chain p k [s]) :=
  (quotient_rank p k s).det

lemma stripe_ample [AmpleAPI] [Grass.API] (s : Step n E) (h : Affine (panel p k s)) :
    RelAmple (src p k [s]) (stripe p k s) :=
  ((Grass.relAmple_pluckerLine (latSpace.hasRank_red p k n s.factor).isBundle.isFinite _).pull
    h.quasiAffine).of_iso (Grass.liftPluckerIso ..)

end chain.panel

namespace pair
open chain

variable (u : List (Step n E)) (x y : Step n E)

abbrev strip : pair p k u [y,x] ⟶ chain p k [y] :=
  snd .. ≫ left p k [y] [x]

def stripEmbed : pair p k u [y,x] ⟶ pb (src p k [y]) (src p k u) :=
  pb.lift (strip ..) (fst ..) condition_src.symm


instance : Mono (stripEmbed p k u x y) where
  right_cancellation {Z} f g eq := by
    have h₁ : f ≫ fst .. = g ≫ fst .. := eq =≫ pb.snd ..
    have h₂ : f ≫ strip .. = g ≫ strip .. := eq =≫ pb.fst ..
    refine hom_ext h₁ (chain.hom_ext_of_le fun i hi => ?_)
    change i ≤ 2 at hi
    match i with
    | 0 => rw [vertex_zero]; exact h₂ =≫ src ..
    | 1 => exact h₂ =≫ vertex _ _ _ 1
    | 2 =>
      rw [vertex_last _ (by exact le_rfl),Category.assoc,Category.assoc,← condition_tgt,← Category.assoc,h₁]
      rfl
    | _+3 => omega

lemma strip_ample [AmpleAPI] [Grass.API] (h : Affine (panel p k y))
    (hr : Representable (fst p k u [y,x])) (hu : UniversallyClosed (fst p k u [y,x])) :
    RelAmple (fst p k u [y,x]) ((panel.stripe p k y).pull (strip ..)) := by
  have ha := (panel.stripe_ample _ _ _ h).base (pb.isPullback _ (src p k u))
  have hm : ClosedImm (stripEmbed p k u x y) := by
    have : PerfectLocal p (pair p k u [y,x]) := by unfold pair; infer_instance
    refine UniversallyClosed.closedImm p (.of_comp hu ha.separated)
      (.of_comp hr ha.representable) (fun K _ => ?_)
    exact (Space.mono_iff_injective _).mp inferInstance _
  exact ha.pull hm.affine.quasiAffine

end OAI.NumberTheory.Langlands.LatticeModifications.pair
