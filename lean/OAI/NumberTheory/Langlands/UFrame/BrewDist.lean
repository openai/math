module

public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Distance between cut sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

open Filter
open scoped Topology

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I) (P : I → Cloud) (d : ℝ) (X : (U.brew P).N)

lemma bsub_dist (p q : U.RawCut P d X) :
    Tendsto (fun i => (len (P i).C).sbDist (p i) (q i)) U.f
      (𝓝 ((len (U.brew P).C).sbDist (U.bsub P d X p) (U.bsub P d X q))) :=
  (U.brew_transfers P).sbDist ((U.brew P).W.eval d X) p q

omit [Serre.Available.{0}] [Brew] in
lemma sbDist_pos {C : Ac} [Abel C] [Measured C] {A : C} {p q : Sb A} (h : p ≠ q) :
    0 < (len C).sbDist p q := by
  refine sub_pos.mpr ((len_faithful C).sb_strictMono A
    (lt_of_le_of_ne (inf_le_left.trans le_sup_left) ?_))
  intro e
  exact h (le_antisymm (le_sup_left.trans (e.ge.trans inf_le_right))
    (le_sup_right.trans (e.ge.trans inf_le_left)))

omit [Serre.Available.{0}] [Brew] in
lemma sbDist_nonneg {C : Ac} [Abel C] [Measured C] {A : C} (p q : Sb A) :
    0 ≤ (len C).sbDist p q :=
  sub_nonneg.mpr ((len C).sb_mono (inf_le_left.trans le_sup_left))

lemma bsub_eq_iff (p q : U.RawCut P d X) :
    U.bsub P d X p = U.bsub P d X q ↔
    Tendsto (fun i => (len (P i).C).sbDist (p i) (q i)) U.f (𝓝 0) := by
  have t := U.bsub_dist P d X p q
  constructor
  · intro e
    simpa only [e,Length.sbDist,sup_idem,inf_idem,sub_self] using t
  · intro hz
    by_contra e
    exact (sbDist_pos e).ne' (tendsto_nhds_unique t hz)

end OAI.NumberTheory.Langlands.UFrame
