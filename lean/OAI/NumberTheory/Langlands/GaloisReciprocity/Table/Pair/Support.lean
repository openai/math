module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Label
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Hereditary

/-!
# Support lemma for labels

For labels commuting across an optimal pair, `hull` of a low atom
represents its conditional support bit (we use just the yes part).

Crucially, given any high cut which splits along the low label and
is nonzero inside a support bit, the corresponding low atom actually
occurs jointly with that cut (`Optimal.hit`). No need to insist the
cut be horizontal!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]
variable {p : Pair L W} {A : Type} {r : Label L A}

def Diagonal (p : Pair L W) (r : Label L A) : Prop :=
  (r.push p.hi).Comm (r.push p.lo)

lemma Diagonal.good (d : p.Diagonal r) (s) : p.Good (r.ev s) := d.ev s s

lemma Flat.switch (r : Label L A) {x : L} (h : p.Flat x) (s : r.Splits x) :
    (r.push p.lo).Splits (p.hi x) := by rw [← h]; exact s.push _

namespace Optimal

variable [RankCC L] (k : p.Optimal)
include k

lemma hull_splits {x : L} (s : (r.push p.hi).Splits (p.lo x)) :
    r.Splits (p.hull x) :=
  fun t => k.splits_hull (s t)

lemma big_splits {x : L} (s : (r.push p.hi).Splits (p.lo x)) (t) :
    r.Splits (p.big x t) :=
  fun u => k.splits_big (e := r.ev u) (s u) t

lemma support_splits (d : p.Diagonal r) (a) : r.Splits (p.hull (r.atom a)) :=
  k.hull_splits (d.atom a)

variable {x : L}

lemma hit_event {e : Event L} (h : p.Good e) (s : (e.map p.lo).Splits (p.hi x))
    (hx : x ≠ ⊥) (he : x ≤ p.hull e.yes) :
    p.hi x ⊓ p.lo e.yes ≠ ⊥ := by
  intro eq
  have xc : x ≤ p.core e.no := by
    rw [k.le_core, ← s, Event.map_yes, eq, bot_sup_eq]
    exact inf_le_right
  exact hx <| le_bot_iff.mp ((k.hull_isCompl h).disjoint he xc)

lemma hit (d : p.Diagonal r) (s : (r.push p.lo).Splits (p.hi x)) (hx : x ≠ ⊥)
    {a} (ha : x ≤ p.hull (r.atom a)) : p.hi x ⊓ p.lo (r.atom a) ≠ ⊥ :=
  k.hit_event (d.good {a}) (s _) hx ha

lemma hit_flat (d : p.Diagonal r) (hf : p.Flat x) (s : r.Splits x) (hx : x ≠ ⊥)
    {a} (ha : x ≤ p.hull (r.atom a)) : x ⊓ r.atom a ≠ ⊥ := by
  intro eq
  exact k.hit d (hf.switch _ s) hx ha (by rw [← hf, ← map_inf, eq, map_bot])

lemma support_hereditary (d : p.Diagonal r) (hf : p.Flat x) (s : r.Splits x) (a) :
    p.hull (r.atom a ⊓ x) = p.hull (r.atom a) ⊓ x :=
  k.hull_inf (d.good {a}) hf (s _)

end Optimal
end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
