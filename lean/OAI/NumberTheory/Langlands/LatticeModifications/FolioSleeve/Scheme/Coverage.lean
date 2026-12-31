module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Tradition
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Badge coverage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme
open Filter Finset
open Easel (Dials dials)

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
  (Lane.tokens ⟨h.n, k, S.shape⟩).sup fun x => (S.stroke (Function.invFun dials h) x).badges.sup Badge.id

private lemma contains {p : Ticket} (e : p.shape = S.shape)
    (h : slotMax S p.name (dials p.draft) < p.draft.get 5) {x} (a : x ∈ p.lane.tokens) :
    (S.stroke p.draft x).badges ⊆ p.badges := by
  by_cases o : ¬ S.lights x
  · rw [unlit_badges _ _ (Lane.listed a) o]
    exact fun _ g => mem_union_left _ (mem_biUnion.mpr ⟨_,a,g⟩)
  let d := Function.invFun dials (dials p.draft)
  have same : S.stroke p.draft x = S.stroke d x := by
    have eq : dials d = dials p.draft := Function.invFun_eq (by exact ⟨_,rfl⟩)
    simp [stroke, not_not.mp o,eq]
  rw [same]
  intro y m
  have k : y.id < p.draft.get 5 := by
    refine lt_of_le_of_lt ?_ h
    unfold slotMax
    rw [← e]
    exact le_trans (le_sup (f := Badge.id) m)
      (le_sup (f := fun z => (S.stroke d z).badges.sup Badge.id) a)
  obtain ⟨_,g,_,_,_,rfl⟩ := Stroke.core m
  refine mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_preimage.mpr (mem_range.mpr k),(Lane.listed a).name,?_⟩)))
  exact (Face.mem_onSlots.mp (band_sub (Lane.listed a) g)).1

lemma Choir.legible (c : S.Choir D t) :
    ∀ᶠ i in U.f, S.Legible (t.design.seq i) (D.tray i) := by
  filter_upwards [(eventually_all_finset D).mpr fun p _ =>
    beyond c.valid_tempo.design (slotMax S p.name)] with i h
  have e (p) (k : p ∈ D.tray i) : p.draft = t.design.seq i := by
    obtain ⟨_,j,rfl⟩ := mem_image.mp k
    rw [← c.tempo _ j]; rfl
  have f (p) (k : p ∈ D.tray i) : p.shape = S.shape := by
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
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
