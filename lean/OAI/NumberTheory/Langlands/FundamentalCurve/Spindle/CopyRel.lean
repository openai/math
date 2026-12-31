module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Tab
import OAI.NumberTheory.Langlands.AF

/-!
# Copying cell relations on columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C}

/-- Column repetition. -/
@[instance_reducible]
def copyRel : (c : Col) → RelA X Y → RelA (c.eval X) (c.eval Y)
  | .zero, _ => .refl _
  | .one, R => R
  | .plus c d, R => (copyRel c R).prod (copyRel d R)

namespace copyRel

lemma grade {ι : Type} [Fintype ι] [LinearOrder ι] (g : Grading X Y ι) (c : Col) (i) :
    (c.grade g).cut i = copyRel c (g.cut i) := by
  induction c with
  | zero | one => rfl
  | plus c d ih jh => rw [copyRel, ← ih, ← jh]; rfl

lemma holds (R : RelA X Y) (c : Col) (x y) :
    copyRel c R x y ↔ ∀ i, R ((c.pack X).proj i x) ((c.pack Y).proj i y) := by
  induction c with
  | zero =>
    exact iff_of_true (show (x : El (0 : C)) = y from Subsingleton.elim (α := El (0 : C)) _ _)
      (fun i => Empty.elim i)
  | one =>
    change R x y ↔ ∀ _ : Unit, R (aid X x) (aid Y y)
    simp
  | plus c d ih jh =>
    rw [copyRel, RelA.prod_rel, ih, jh]
    simp [Col.pack, Pack.plus, Col.pos]

lemma mono {R R' : RelA X Y} (h : R ≤ R') (c : Col) : copyRel c R ≤ copyRel c R' := by
  intro x y; simp only [holds]; exact fun a i => h (a i)

lemma inc (R : RelA X Y) (c : Col) (i) :
    R.Maps (copyRel c R) ((c.pack X).inc i) ((c.pack Y).inc i) := by
  intro x y h
  rw [holds]
  intro j
  rw [← Mor.seq_apply, ← Mor.seq_apply]
  by_cases e : i = j
  · simpa [e]
  · rw [(c.pack X).off e, (c.pack Y).off e]
    simp

lemma proj (R : RelA X Y) (c : Col) (i) :
    (copyRel c R).Maps R ((c.pack X).proj i) ((c.pack Y).proj i) :=
  fun _ _ h => (holds ..).mp h i

end copyRel

private lemma packCriterion {ι : Type} [Fintype ι] (p : Pack X Z ι) (q : Pack Y W ι)
    (R : RelA X Y) (S : RelA Z W)
    (inc : ∀ i, R.Maps S (p.inc i) (q.inc i))
    (proj : ∀ i, S.Maps R (p.proj i) (q.proj i)) (x y) :
    S x y ↔ ∀ i, R (p.proj i x) (q.proj i y) := by
  classical
  refine ⟨fun h i => proj i h, fun h => ?_⟩
  have k (s : Finset ι) :
      S ((∑ i ∈ s, p.proj i ≫ₐ p.inc i).act x)
        ((∑ i ∈ s, q.proj i ≫ₐ q.inc i).act y) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp only [Finset.sum_insert his, Mor.add_apply, Mor.seq_apply]
      exact S.add (inc i (h i)) ih
  simpa using k Finset.univ

variable [Tensor C]

lemma lexCell.map_left {X' Y' : C}
    {R : RelA X Y} {R' : RelA X' Y'} {f : Mor X X'} {g : Mor Y Y'}
    (h : R.Maps R' f g) (T : RelA Z W) :
    (lexCell R T).Maps (lexCell R' T) (f ▷ₐ Z) (g ▷ₐ W) := by
  let a : AT (tLeft Y) (tLeft Y') :=
    ⟨fun _ => g ▷ₐ _,fun z => (wl_seq_wr ..).trans (wr_seq_wl ..).symm⟩
  rintro x y ⟨m,u,v⟩
  exact ⟨_,(tRight Z).relMap_maps h u,a.relMap_maps T v⟩

lemma copyRel.lex (R : RelA X Y) (T : RelA Z W) (c : Col) (x y) :
    copyRel c (lexCell R T)
      ((c.af (tRight Z) X).inv x) ((c.af (tRight W) Y).inv y) ↔
      lexCell (copyRel c R) T x y := by
  let p := (c.pack X).af (tRight Z)
  let q := (c.pack Y).af (tRight W)
  rw [copyRel.holds, packCriterion p q (lexCell R T) _
    (fun i => lexCell.map_left (copyRel.inc R c i) T)
    (fun i => lexCell.map_left (copyRel.proj R c i) T)]
  refine forall_congr' fun i => ?_
  rw [← Mor.seq_apply, ← Mor.seq_apply]
  change lexCell R T ((p.map (c.pack (X ⊗ₒ Z)) (aid _) ≫ₐ _).act x)
    ((q.map (c.pack (Y ⊗ₒ W)) (aid _) ≫ₐ _).act y) ↔ _
  rw [Pack.map_proj, Pack.map_proj,Mor.seq_aid,Mor.seq_aid]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
