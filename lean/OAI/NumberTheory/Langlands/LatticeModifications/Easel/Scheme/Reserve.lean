module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Brush.Bristle
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed

/-!
# Unary badge coverage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme
open Filter Finset

variable {S : Scheme}

variable {I : Type} {U : UFrame I} {D E : Deck U} {t : Tempo U}

lemma Choir.valid_tempo (c : S.Choir D t) : t.Valid := by
  obtain ⟨_,k⟩ := c.nonempty
  exact c.tempo _ k ▸ c.valid.tempo _ k

private lemma beyond {d : Design U} (v : d.Valid) (f : Dials → ℕ) :
    ∀ᶠ i in U.f, f (dials (d.seq i)) < (d.seq i).get 5 := by
  obtain ⟨e,m,-,-,r⟩ := v.timing
  refine fresh_above ?_ (r 5).2
  filter_upwards [(r 0).1.mono (m (show 1 ≤ 5 by decide)),(r 3).1.mono (m (show 4 ≤ 5 by decide)),
    (r 4).1] with i n b c
  filter_upwards [n,b,c] with j n b c
  exact congrArg f (Dials.mk.injEq .. |>.mpr ⟨n,b,Subtype.ext (congrArg Nat.succ c)⟩)

private def slotMax (S : Scheme) (k : ℕ) (h : Dials) : ℕ :=
  (Lane.tokens ⟨h.n, k, S.face⟩).sup fun x => (S.brush h x).badges.sup Badge.id

private lemma contains {p : Ticket} (e : p.shape = S.face)
    (h : slotMax S p.name (dials p.draft) < p.draft.get 5) {x} (a : x ∈ p.lane.tokens) :
    (S.brush (dials p.draft) x).badges ⊆ p.badges := by
  intro y m
  have k : y.id < p.draft.get 5 := by
    refine lt_of_le_of_lt ?_ h
    unfold slotMax
    rw [← e]
    exact le_trans (le_sup (f := Badge.id) m)
      (le_sup (f := fun z => (S.brush (dials p.draft) z).badges.sup Badge.id) a)
  obtain ⟨_,_,_,rfl⟩ := Brush.core m
  refine mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_preimage.mpr (mem_range.mpr k),(Lane.listed a).name,?_⟩)))
  rw [e]
  exact mem_singleton_self _

lemma Choir.legible (c : S.Choir D t) :
    ∀ᶠ i in U.f, S.Legible (t.design.seq i) (D.tray i) := by
  filter_upwards [(eventually_all_finset D).mpr fun p _ =>
    beyond c.valid_tempo.design (slotMax S p.name)] with i h
  have e (p) (k : p ∈ D.tray i) : p.draft = t.design.seq i := by
    obtain ⟨_,j,rfl⟩ := mem_image.mp k
    rw [← c.tempo _ j]; rfl
  have f (p) (k : p ∈ D.tray i) : p.shape = S.face := by
    obtain ⟨_,j,rfl⟩ := mem_image.mp k
    exact c.shape _ j
  refine ⟨c.valid.tray_names i,f,e,?_⟩
  intro p k x a
  rw [← e p k]
  apply contains (f p k) _ a
  rw [e p k]
  obtain ⟨_,j,rfl⟩ := mem_image.mp k
  exact h _ j

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
