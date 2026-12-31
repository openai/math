module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Unmarked tracks

Here by unmarked we mean that there is no *required* marker.

Steps can later be used as glides after adding a marker, e.g. by
whiskering on the left with a batch such as a stamp. `holds_wl`
convenience lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty}
  {u y z : I → Qty} {a b : Batch M.N}
  {S E : I → Tokens} {r : Region M} {t : ℝ}

namespace Tow

structure Card (s : Station I) (x : Qty) (t : ℝ) (S : I → Tokens)
    (a : Batch M.N) (y : I → Qty) : Prop where
  approaches : Approaches s.U s.F y x
  term : ∀ᶠ i in s.U.f, ∀ j,
    deg (word ((a i).term j)) = ((a i).term j).g ∧ (word ((a i).term j)).width = y i
  shelf : ∀ᶠ i in s.U.f, a.use i ⊆ S i
  tends : Tendsto (weight M a) s.U.f (𝓝 t)

private def blank : Marker := ⟨default, ∅, default, 0, false⟩
private theorem blank_word : blank.word = ∅ := by simp [Marker.word, blank]

private theorem Card.rides (p : Card s x t S a y) :
    Rides s.U s.K (fun _ => blank) a y :=
  p.term.mono fun _ g j =>
    ⟨(g j).1, ⟨by rw [blank_word]; exact Finset.empty_subset _,
      by simp [Kit.Before, blank_word]⟩, (g j).2⟩

private theorem Card.stable (p : Card s x t S a y) :
    Stable s.U s.K (fun _ => blank) (fun _ => x) E
      (Card s x t (fun i => S i ∪ E i)) a y :=
  fun _ _ e r wt sub =>
    ⟨e.elim (fun k => k.symm ▸ p.approaches) (fun k => k.symm ▸ .const p.approaches.supports),
     Eventually.mono r (fun _ g j => ⟨(g j).1, (g j).2.2⟩),
     (sub.and p.shelf).mono (fun _ g =>
       g.1.trans (Finset.union_subset_union g.2 (Finset.Subset.refl _))),
     p.tends.congr' wt.symm⟩

theorem Card.tow (p : Card s x t S a y) (q : Card s x t S b z)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone s.U r)
    (ammo : ∀ᶠ i in s.U.f, Disjoint (E i) (S i) ∧ ∃ A B : Tokens,
      A ∪ B = E i ∧ Disjoint A B ∧ A.width = x ∧ B.width = -x) :
    Track s.U r (Card s x t (fun i => S i ∪ E i)) a y b z := by
  have h : Bridge s.U s.K (fun _ => blank) (fun _ => x) S E :=
    ammo.mono fun _ g => ⟨g.1, by simp [blank_word,Kit.Before], g.2⟩
  exact (h.mono ((p.shelf.and q.shelf).mono (fun _ g => Finset.union_subset g.1 g.2))).tow
    wealth hr p.rides q.rides p.approaches.le q.approaches.le p.stable q.stable

end Tow

variable {d : Batch M.N} {m : I → Marker} {c : ℝ} {w : Qty}

theorem Tow.Card.moment_mul (p : Card s x t S a y)
    (v : Allowed s.U s.K s.F S) (sp : RoleSpare s.U S)
    (g : Moment s d w u m c) (k : (Sack.uniform d u m).Fit s S) :
    Moment s (d.mul a) (w+x) (u+y) m (c*t) := by
  rw [← p.tends.limUnder_eq]
  exact g.wr ⟨v.mono p.shelf,sp.mono p.shelf,p.term,bounded_above p.tends⟩
    (k.mono p.shelf) (g.near.plus_approach p.approaches)

theorem GlideLaw.holds_wl (law : GlideLaw s M)
    (p : Tow.Card s x t S a y) (q : Tow.Card s x t S b z)
    (le : ∀ᶠ i in s.U.f, y i ≤ z i) {f : Tape M a b} (fgl : f.Glides s.U)
    (v : Allowed s.U s.K s.F S) (sp : RoleSpare s.U S)
    (g : Moment s d w u m c) (k : (Sack.uniform d u m).Fit s S) (wx : s.F.White (w+x))
    {o : Lamps M} (h : Aboard s o) :
    let l : Tape M (d.mul a) (d.mul b) := fun i => (f.val i).wl (d i)
    l.Neutral s o ∧ ∀ P : Plate o, Squeeze s (w+x) (w+x) P P → l.Fills s P P := by
  refine law h (p.moment_mul v sp g k) (q.moment_mul v sp g k) wx ?_ ?_ ?_
  · simpa [Abuts] using q.approaches.tendsto.sub p.approaches.tendsto
  · exact le.mono fun _ e => add_le_add_right e _
  · filter_upwards [fgl, k, g.deck, p.shelf, q.shelf] with i t r u a b
    exact pierKit.wl _ t (fun j => (u.1 j).1) (r.1.mono_right (Finset.union_subset a b))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
