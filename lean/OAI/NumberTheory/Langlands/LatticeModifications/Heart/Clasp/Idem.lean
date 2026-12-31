module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
import OAI.NumberTheory.Langlands.AbelRebase
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Idempotent recognition through flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

open scoped Ac

open Filter

variable {C : Ac.{0}} [Abel C]

/-- Idempotents with ranges and kernels both ordered in one direction agree. -/
lemma idem_eq {Z : C} {f g : Mor Z Z} (a : f ≫ₐ f = f) (b : g ≫ₐ g = g)
    (r : f.range ≤ g.range) (k : f.ker ≤ g.ker) : f = g := by
  have w : f.range ≤ (aid _ - g).ker := r.trans (Mor.range_le_ker_iff.mpr (by
    rw [Mor.seq_sub,Mor.seq_aid,b,sub_self]))
  have v : (aid _ - f).range ≤ g.ker := le_trans (Mor.range_le_ker_iff.mpr (by
    rw [Mor.sub_seq,Mor.aid_seq,a,sub_self])) k
  rw [Mor.range_le_ker_iff,Mor.seq_sub,Mor.seq_aid,sub_eq_zero] at w
  rw [Mor.range_le_ker_iff,Mor.sub_seq,Mor.aid_seq,sub_eq_zero] at v
  exact w.trans v.symm

variable [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {H : I → Heart}
  {E : AF C (step U H).C} {X Y : C}
  {X' Y' : ∀ i, (H i).C}
  (x : Clasp E X X') (y : Clasp E Y Y')

lemma tint_ker (e : E.Exact) (f : Mor X Y) (k : ∀ i, Sb (X' i)) :
    x.Tints f.ker k ↔ (x.lift y f).ker = (plan U H).sub x.obj k := by
  have s : E.map f ≫ₐ y.iso.hom = x.iso.hom ≫ₐ x.lift y f := by
    rw [lift,raₐ% IsoA.hom_inv]
  rw [← e.rebase_ker s]; rfl

lemma tint_range (e : E.Exact) (f : Mor X Y) (k : ∀ i, Sb (Y' i)) :
    y.Tints f.range k ↔ (x.lift y f).range = (plan U H).sub y.obj k := by
  have s : E.map f ≫ₐ y.iso.hom = x.iso.hom ≫ₐ x.lift y f := by
    rw [lift,raₐ% IsoA.hom_inv]
  rw [← e.rebase_range s]; rfl

variable {x y}

lemma Rel.tint_ker {f : Mor X Y} {f'} (h : x.Rel y f f') (e : E.Exact) :
    x.Tints f.ker (fun i => (f' i).ker) := by
  rw [Clasp.tint_ker x y e, ← h]
  exact ((plan U H).sub_ker ..).symm

lemma Rel.tint_range {f : Mor X Y} {f'} (h : x.Rel y f f') (e : E.Exact) :
    y.Tints f.range (fun i => (f' i).range) := by
  rw [Clasp.tint_range x y e, ← h]
  exact ((plan U H).sub_range ..).symm

lemma rel_idem (e : E.Exact)
    {f : Mor X X} {f' : ∀ i, Mor (X' i) (X' i)} (a : f ≫ₐ f = f)
    (b : ∀ᶠ i in U.f, f' i ≫ₐ f' i = f' i)
    {r k} (hr : x.Tints f.range r) (hk : x.Tints f.ker k)
    (c : ∀ᶠ i in U.f,
      (r i ≤ (f' i).range ∧ k i ≤ (f' i).ker) ∨
      ((f' i).range ≤ r i ∧ (f' i).ker ≤ k i)) :
    x.Rel x f f' := by
  let P := plan U H
  let Z := x.obj
  change P.map Z Z f' = x.lift x f
  have a' : x.lift x f ≫ₐ x.lift x f = x.lift x f := by rw [← lift_seq,a]
  have b' : P.map Z Z f' ≫ₐ P.map Z Z f' = P.map Z Z f' := by
    rw [← P.map_seq]
    exact P.map_congr_ae _ _ b
  rw [tint_range x x e] at hr
  rw [tint_ker x x e] at hk
  rcases Ultrafilter.eventually_or.mp c with h|h
  · symm
    apply idem_eq a' b'
    · rw [hr, ← P.sub_range]; exact P.sub_mono_ae _ (h.mono fun _ hi => hi.1)
    · rw [hk, ← P.sub_ker]; exact P.sub_mono_ae _ (h.mono fun _ hi => hi.2)
  apply idem_eq b' a'
  · rw [hr, ← P.sub_range]; exact P.sub_mono_ae _ (h.mono fun _ hi => hi.1)
  · rw [hk, ← P.sub_ker]; exact P.sub_mono_ae _ (h.mono fun _ hi => hi.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp
