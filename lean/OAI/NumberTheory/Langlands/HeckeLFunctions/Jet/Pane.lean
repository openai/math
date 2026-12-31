module

public import OAI.NumberTheory.Langlands.BatteryPair
import OAI.Combinatorics.Langlands.GapSup

/-!
# Two moving cuts in the double jet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open Combinatorics.Langlands

open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {H K X Y Z : C}
  (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)

/-- Intersection in the double jet. -/
def pane (p : S.Cut (H ⊗ₒ Z)) (q : S.Cut (K ⊗ₒ Z)) : S.Cut (K ⊗ₒ H ⊗ₒ Z) :=
  M.cut p ⊓ S.sys.pre (tSlide K H Z).hom (L.cut q)

def look (S : Scope C) : AF S.cat S.D where
  obj X := S.F X
  map f := f
  map_seq _ _ := rfl
  map_add _ _ := rfl
  map_aid _ := rfl

lemma pull_rk (e : IsoA (S.i X) (S.i Y)) (p : S.Cut Y) :
    rk (S.pull e.hom p) = rk p := by
  change (len S.D).sb (((look S).iso e).hom.pull p) = _
  erw [IsoA.pull_eq_push, Length.sb_push_monic _ (IsoA.inv_monic _)]
  rfl

lemma pull_inf (f : S.A X Y) (p q : S.Cut Y) :
    S.pull f (p ⊓ q) = S.pull f p ⊓ S.pull f q :=
  (S.val f).pull_inf p q

lemma pull_gap (e : IsoA (S.i X) (S.i Y)) (p q : S.Cut Y) :
    gap (S.pull e.hom p) (S.pull e.hom q) = gap p q := by
  rw [gap, ← pull_inf, pull_rk, pull_rk]
  rfl

lemma pull_seq (f : S.A X Y) (g : S.A Y Z) (p : S.Cut Z) :
    S.pull (f ≫ₐ g) p = S.pull f (S.pull g p) :=
  (S.val f).seq_pull (S.val g) _

theorem pane_pull (c : L.Commute M)
    (f : S.A X Y) (p : S.Cut (H ⊗ₒ Y)) (q : S.Cut (K ⊗ₒ Y)) :
    S.pull (L.comb M f) (pane L M p q) =
      pane L M (S.pull (L.arr f) p) (S.pull (M.arr f) q) := by
  rw [pane, pane, pull_inf, L.pull, M.pull]
  refine congrArg (_ ⊓ ·) ?_
  change S.pull (M.arr (L.arr f)) (S.pull (S.i.map _) _) = S.pull (S.i.map _) _
  rw [← pull_seq, (c _).symm.arrow, pull_seq]

lemma load_gap (p q : S.Cut Z) :
    gap (L.cut p) (L.cut q) = S.sys.mass H * gap p q := by
  rw [gap, gap, ← L.inf, L.rank, L.rank, mul_sub]

theorem pane_gap (p p' : S.Cut (H ⊗ₒ Z)) (q q' : S.Cut (K ⊗ₒ Z)) :
    gap (pane L M p q) (pane L M p' q') ≤
      S.sys.mass K * gap p p' + S.sys.mass H * gap q q' := by
  refine (gap_inf₂ ..).trans (le_of_eq ?_)
  rw [load_gap, ← load_gap L]
  congr 1
  exact pull_gap (S.i.iso _) _ _

theorem pane_rank (c : L.Commute M)
    (f : IsoA (S.i Z) (S.i Z))
    (p p' : S.Cut (H ⊗ₒ Z)) (q q' : S.Cut (K ⊗ₒ Z)) :
    rk (pane L M p q) - rk (pane L M p' q') ≤
      S.sys.mass K * gap p (S.pull (L.arr f.hom) p') +
      S.sys.mass H * gap q (S.pull (M.arr f.hom) q') := by
  refine le_trans ?_ (pane_gap L M ..)
  rw [← pane_pull L M c, gap]
  let g : IsoA (S.i (K ⊗ₒ H ⊗ₒ Z)) (S.i (K ⊗ₒ H ⊗ₒ Z)) := M.functor.iso (L.functor.iso f)
  exact sub_le_sub_left ((rk_mono inf_le_right).trans_eq
    (pull_rk g _)) _

theorem pane_mono {p p' : S.Cut (H ⊗ₒ Z)} {q q' : S.Cut (K ⊗ₒ Z)}
    (hp : p ≤ p') (hq : q ≤ q') :
    pane L M p q ≤ pane L M p' q' := by
  have := pane_gap L M p p' q q'
  rw [gap_eq_zero.mpr hp, gap_eq_zero.mpr hq, mul_zero, mul_zero, add_zero] at this
  exact gap_eq_zero.mp (this.antisymm (gap_nonneg ..))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
