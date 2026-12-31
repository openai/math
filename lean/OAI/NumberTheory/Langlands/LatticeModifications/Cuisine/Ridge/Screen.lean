module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route

/-!
# Joint pullback and exact functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {C D H : Ac} [Abel C] [Abel D] [Abel H] {A : Type*} [Finite A]
variable {X X' : C} {Y Y' : A → C}
  {f : (i : A) → Mor X (Y i)} {g : (i : A) → Mor X' (Y' i)}
  {s : (i : A) → Sb (Y i)} {t : (i : A) → Sb (Y' i)}

lemma le_screen {K : Sb X} : K ≤ screen f s ↔ ∀ i, (f i).push K ≤ s i := by
  unfold screen
  simp [Finset.le_inf_iff, Mor.push_le_iff]

lemma screen_pass (f : (i : A) → Mor X (Y i)) (s) (i) :
    (f i).push (screen f s) ≤ s i :=
  le_screen.mp le_rfl i

lemma pull_screen (a : Mor X' X) :
    a.pull (screen f s) = screen (fun i => a ≫ₐ f i) s := by
  apply eq_of_forall_le_iff
  intro K
  simp only [← Mor.push_le_iff, le_screen, Mor.seq_push]

lemma push_screen_le {h : Mor X X'} (k : (i : A) → Mor (Y i) (Y' i))
    (square : ∀ i, h ≫ₐ g i = f i ≫ₐ k i)
    (le : ∀ i, (k i).push (s i) ≤ t i) :
    h.push (screen f s) ≤ screen g t := by
  refine le_screen.mpr fun i => ?_
  rw [← Mor.seq_push, square, Mor.seq_push]
  exact ((k i).push_mono (screen_pass ..)).trans (le i)

lemma push_screen {h : IsoA X X'} (k : (i : A) → IsoA (Y i) (Y' i))
    (square : ∀ i, h.hom ≫ₐ g i = f i ≫ₐ (k i).hom)
    (eq : ∀ i, (k i).hom.push (s i) = t i) :
    h.hom.push (screen f s) = screen g t := by
  refine le_antisymm (push_screen_le _ square (fun i => (eq i).le)) ?_
  rw [h.push_eq_pull, ← Mor.push_le_iff]
  apply push_screen_le (fun i => (k i).inv)
  · intro i
    calc
      _ = h.inv ≫ₐ ((f i ≫ₐ (k i).hom) ≫ₐ (k i).inv) := by simp
      _ = _ := by rw [← square]; simp
  · intro i
    simp [← eq, ← Mor.seq_push]

omit [Finite A] in
private lemma sub_finset {F : AF C D} (e : F.Exact) (r : Finset A) (u : A → Sb X) :
    F.sub (r.inf u) = r.inf (F.sub ∘ u) := by
  classical
  induction r using Finset.induction_on with
  | empty => exact F.sub_top
  | insert i r _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, e.sub_inf, ih]
    rfl

lemma sub_screen {F : AF C D} (e : F.Exact) :
    F.sub (screen f s) =
      screen (fun i => F.map (f i)) (fun i => F.sub (s i)) := by
  simp only [screen, sub_finset e, Function.comp_def, e.sub_pull]

open Tide

lemma paints_screen {L : AF C H} {R : AF D H} (l : L.Exact) (r : R.Exact)
    {X' : D} {Y' : A → D} {g : (i : A) → Mor X' (Y' i)} {t : (i : A) → Sb (Y' i)}
    {h : IsoA (L X) (R X')} {k : (i : A) → IsoA (L (Y i)) (R (Y' i))}
    (square : ∀ i, Clinks L R h (k i) (f i) (g i))
    (eq : ∀ i, Paints L R (k i) (s i) (t i)) :
    Paints L R h (screen f s) (screen g t) := by
  rw [Paints, sub_screen l, sub_screen r]
  exact push_screen k (fun i => Eq.symm (square i)) eq

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
