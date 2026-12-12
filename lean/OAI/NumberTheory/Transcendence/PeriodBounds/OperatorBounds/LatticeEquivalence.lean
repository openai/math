module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ColumnOperators
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Reindexing

/-!
# Track equivalence in the lattice

Adapted from Schanuel.Presentation.Reindexing, Schanuel.Presentation.LiteralProduct, Schanuel.Presentation.Subquotient.
Both places, eventual equivalence sufficient.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Matrix
open scoped Classical

lemma ValuationType.Low.perm {f : ValuationType} {t : ℝ} {m n : PortLayout} [DecidableEq m.port]
    (e : m.port ≃ n.port) (h : m.net.Local n.net e) :
    f.Low t m n (e.pmat ℂ) 0 :=
  .intro le_rfl (Cost.perm (t := t) e h).tp (by rw [zero_div, Real.exp_zero]; exact .perm _)

variable {ι : Type} {m : ValuedScale ι} {d e : Bulk ι} {X Y : Frame ι}

namespace Scroll

lemma lit_track {p : Scroll m d X} {q : Scroll m e Y} {s : ∀ i, X i ≃ Y i}
    (h : ∀ᶠ i in m.U, (p.pp i).Track (q.pp i) (s i)) :
    p.Lit q (fun i => (s i).pmat ℂ) := by
  refine lit_zero_budget (h.mono ?_)
  rintro i ⟨σ,hl,ht⟩
  refine ⟨_,.perm σ hl,?_⟩
  intro v x hx
  rw [Equiv.pmat_mulVec, Equiv.pmat_mulVec]
  exact (ht v x).mp hx

variable [Hot] (C : PriceSystem ι)
  {p p' : Scroll C.mood d X} {q : Scroll C.mood d Y}

lemma Lit.arrow {M : Mats Y X} (h : p.Lit q M) : (p.lat C).Arrow (q.lat C) M := by
  cases C using PriceSystem.split
  · exact Rep.Lit.lat_arrow h
  · exact ValuedPresentation.Lit.lat_arrow h

lemma Lit.le (h : p.Lit p' 1) : p.lat C ≤ p'.lat C :=
  (AmbientLattice.arrow_one_iff ..).mp (h.arrow C)

lemma reindex_track {s : ∀ i, X i ≃ Y i}
    (h : ∀ᶠ i in C.U, (p.pp i).Track (q.pp i) (s i)) :
    (p.lat C).reindex Y s = q.lat C :=
  AmbientLattice.push_eq_of_inverse (fun _ => Equiv.pmat_mul_symm _) ((lit_track h).arrow C)
    ((lit_track (h.mono fun _ hi => hi.symm)).arrow C)

lemma lat_eq_track (h : ∀ᶠ i in C.U, (p.pp i).Track (p'.pp i) (.refl _)) :
    p.lat C = p'.lat C := by
  apply le_antisymm
  · apply Lit.le; simpa using! lit_track h
  · apply Lit.le; simpa using! lit_track (h.mono fun _ hi => hi.symm)

lemma lat_congr (h : ∀ᶠ i in C.U, p.pp i = p'.pp i) : p.lat C = p'.lat C :=
  lat_eq_track C (h.mono fun _ hi => by rw [hi]; exact .refl _)

end Scroll

lemma Twist.move_perm_track [Hot] (C : PriceSystem ι) {A B : Safe C.mood}
    {p : Scroll C.mood A.bulk A} {q : Scroll C.mood B.bulk B} {s : ∀ i, A i ≃ B i}
    (h : ∀ᶠ i in C.U, (p.pp i).Track (q.pp i) (s i)) :
    (Twist.perm (X := A) (Y := B) s).move C (p.lat C) = q.lat C := by
  rw [Twist.move, ← Scroll.lat_rescale]
  exact Scroll.reindex_track C h

end OAI.NumberTheory.Transcendence.PeriodBounds
