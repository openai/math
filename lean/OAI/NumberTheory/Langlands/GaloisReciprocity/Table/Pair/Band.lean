module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Support
import Mathlib.Data.Set.Finite.Basic

/-!
# Feasible supports

For a diagonal label we use just the *positive* notion of support:
a set of letters is feasible if some nonzero flat split band is in
all the corresponding hulls. No need to form a support measurement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]
variable {p : Pair L W} {A : Type} {r : Label L A}

/-- A band witnessing simultaneous support. -/
structure Band (p : Pair L W) (r : Label L A) (B : Set A) (x : L) : Prop where
  flat : p.Flat x
  split : r.Splits x
  live : x ≠ ⊥
  cover : ∀ a ∈ B, x ≤ p.hull (r.atom a)

def Feasible (p : Pair L W) (r : Label L A) (B : Set A) : Prop :=
  ∃ x, p.Band r B x

lemma band_top [Nontrivial L] (p : Pair L W) (r : Label L A) :
    p.Band r ∅ ⊤ :=
  ⟨p.flat_top, r.splits_top, top_ne_bot, by simp⟩

variable [RankCC L]

lemma Optimal.band_hit (k : p.Optimal) (d : p.Diagonal r) {B : Set A} {x : L}
    (u : p.Band r B x) (a : B) :
    x ⊓ r.atom a ≠ ⊥ :=
  k.hit_flat d u.flat u.split u.live (u.cover _ a.2)

lemma Optimal.feasible [Finite A] (k : p.Optimal) (d : p.Diagonal r)
    {x : L} (hx : x ≠ ⊥) {B : Set A} (h : ∀ a ∈ B, x ≤ p.hull (r.atom a)) :
    p.Feasible r B := by
  let : Nontrivial L := ⟨_, _, hx⟩
  suffices ∃ y, x ≤ y ∧ p.Band r B y by
    obtain ⟨y, _, hy⟩ := this
    exact ⟨y, hy⟩

  induction B, B.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨⊤, le_top, p.band_top _⟩
  | @insert a B _ _ IH =>
    obtain ⟨y, hy, u⟩ := IH (fun b hb => h b (Set.mem_insert_of_mem _ hb))
    have h' := le_inf hy (h a (Set.mem_insert ..))
    refine ⟨_, h', u.flat.inf (k.hull_flat _), u.split.inf (k.support_splits d a),
      ne_bot_of_le_ne_bot hx h', ?_⟩
    rintro b (rfl | hb)
    · exact inf_le_right
    · exact inf_le_left.trans (u.cover _ hb)

lemma Optimal.feasible_insert [Finite A] (k : p.Optimal) (d : p.Diagonal r)
    {x : L} {B : Set A} (u : p.Band r B x) {a}
    (ha : x ⊓ r.atom a ≠ ⊥) :
    p.Feasible r (insert a B) := by
  apply k.feasible d ha
  rintro b (rfl | hb)
  · exact inf_le_right.trans (k.le_hull _)
  · exact inf_le_left.trans (u.cover _ hb)

end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
