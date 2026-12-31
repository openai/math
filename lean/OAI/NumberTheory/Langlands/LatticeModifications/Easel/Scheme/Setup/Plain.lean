module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Retain
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Writes
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Clone

/-!
# Plain tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

variable {N : Ac.{0}} [Tensor N] {r : RateCard} {c : Cost N} {w : Weave N Badge}
  {vol : (Col → ℝ) → ℝ} {j : Job}

open Insert

namespace Setup

variable (h : S.Setup d T r c w j)
include h

lemma writes : S.Writes d T w.b (S.book d w) :=
  h.legible.writes h.installation.valid h.installation.flat

lemma single_from (a : TestWord S.face T.kit j.R A m) (b : Box S.face T.kit j.R B)
    (k : Disjoint A B) (p : A.Plain) (q : B.Plain) {t}
    (i : Single c (w.b.mul (S.base d A) (S.base d B) (S.base d A ∪ S.base d B))
      t (j.e * r.unit (S.base d A))) :
    Single c ((S.book d w).mul A B (A ∪ B)) t (j.e * (S.scale d r).unit m) := by
  have v := union_subset a.valid b.valid
  rw [← base_union,h.unit a] at i
  intro _ _
  exact Single.congr i (h.writes.page a.valid p) (h.writes.page b.valid q)
    (h.writes.page v (p.union q)) (h.writes.mul ⟨k,rfl⟩ v (p.union q))

lemma plain [RotorKit.{0,0}] (a : TestWord S.face T.kit j.R A m) (b : Box S.face T.kit j.R B)
    (k : Disjoint A B) (e : T.kit.Before B m.word) (p : A.Plain) (q : B.Plain) :
    Single c ((S.book d w).mul A B (A ∪ B)) none (j.e * (S.scale d r).unit m) := by
  rcases B.eq_empty_or_nonempty with rfl|n
  · rw [union_empty]
    intro _ _
    exact High.single h.meter ((High.empty h.meter h.valid a.valid).mono
      (mul_nonneg j.epos.le ((S.scale d r).unit_pos m).le))
  intro _ _
  exact h.single_from a b k p q (h.spin.free (h.multi a) (h.multi_of b.valid n)
    (S.base_disjoint d k) (mark_lags d a.marked a.slots e)
    (by rw [← base_union]; exact h.up (a.union b k e) (p.union q))
    (stroke S d n).balanced)

lemma trim {n} (a : TestWord S.face T.kit j.R A m) (b : TestWord S.face T.kit j.R B n)
    (k : Disjoint A B) (e : T.kit.Before B m.word) (p : A.Plain) (q : B.Plain)
    (z : Margin S.face j.d B) :
    Single c ((S.book d w).mul A B (A ∪ B))
      (some (j.η * (S.scale d r).unit n)) (j.e * (S.scale d r).unit m) := by
  rw [← h.unit b]
  intro _ _
  exact h.single_from a b.toBox k p q (h.swivel.trim _ _ (h.multi a) (h.multi b)
    (S.base_disjoint d k) (mark_lags d a.marked a.slots e)
    (by rw [← base_union]; exact h.up (a.union b.toBox k e) (p.union q))
    (h.fat b q z))

lemma print_plain {b} (f : Fixture T S.face j b A C m) (p : A.Plain) (t)
    (o : t = none ∨ (t = some (j.η * (S.scale d r).unit m) ∧ Margin S.face j.d C)) :
    Printed c (S.book d w) (S.scale d r) b A C m t (2*j.e) := by
  have plain' := p.union f.plain
  have copies : b.copies (S.scale d r) m = fun i =>
      r.copies (S.base d (A ∪ C)) (S.base d (A ∪ b.word i)) b.n := by
    funext i
    rw [Bank.copies,RateCard.copies,h.unit f.total,h.unit (f.left i)]
  intro _ _
  refine Printed.mono ?_ (show j.e ≤ 2*j.e by linarith [j.epos])
  unfold Printed
  rw [copies, ← h.unit f.total]
  intro _ _
  refine Row.congr
    (h.swivel.bank f.count _ _ _ (h.bank f) (h.up f.total plain') t ?_)
    (funext fun i => h.writes.page (f.left i).valid (Fixture.lp i p))
    (funext fun i => h.writes.page (f.right i).valid (f.rp i))
    (h.writes.page f.total.valid plain')
    (fun i => h.writes.mul (f.cat i) f.total.valid plain')
  rcases o with z|⟨z,y⟩
  · exact .inl ⟨z,fun i => (stroke S d (test_nonempty (f.right i))).balanced⟩
  · exact .inr ⟨(h.unit f.total).symm ▸ z,
      fun i => h.fat (f.right i) (f.rp i) (f.margin i y)⟩

end Setup
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
