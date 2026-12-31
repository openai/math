module

public import OAI.NumberTheory.Langlands.LatticeModifications.Siesta.Remit
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Stretch
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Easel-funded short days
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

namespace Easel.Scheme
open Siesta Vacuum

variable {S : Scheme} {d : Draft} {T : Tray}

lemma Legible.remit (L : S.Legible d T) :
    Remit T S.face (T.shelf S.face) (S.base d) where
  sub sub _ := L.base sub
  cat cat _ _ := S.base_cat d cat
  lags _ _ _ mark slots _ _ _ bef := mark_lags d mark slots bef
  stretch k := ⟨stretch d (S.tone k), stretch_pos .., fun _ s p lane =>
    L.steps_width s p fun t ht => congrArg S.tone (lane t ht)⟩

lemma Legible.rated (L : S.Legible d T) {s : Scale} {r : RateCard}
    (sorted : r.Sorted T)
    (factor : ∀ t ∈ T.kit.tokens, s.factor t = (S.scale d r).factor t) :
    Rated T S.face (S.base d) s r := by
  intro A m sub _ _ mark slots
  rw [L.unit sub mark slots sorted]
  exact (Finset.prod_congr rfl fun t ht => factor t (sub (mark.subset ht))).symm

variable {N : Ac.{0}} [Tensor N]

lemma Writes.stamped {b : Book N Badge} {v} (h : S.Writes d T b v)
    {R : Graded N (Token → ℤ)}
    (agrees : Book.Agrees T.kit.tokens R.book v) :
    Stamped T (S.base d) b R where
  page s p := (agrees.obj s).trans (h.page s p)
  book_mul c s p := (agrees.mul c s).trans (h.mul c s p)

lemma Choir.frozen {I : Type} {U : UFrame I} {D : Deck U} {t} (h : S.Choir D t) :
    D.epoch.Frozen (fun i => S.base (t.design.seq i)) := by
  obtain ⟨a,m⟩ := h.nonempty
  rw [← h.tempo a m]
  filter_upwards [h.valid.design_frozen m] with i e
  filter_upwards [e] with j g
  exact congrArg S.base g

end Easel.Scheme
end OAI.NumberTheory.Langlands.LatticeModifications
