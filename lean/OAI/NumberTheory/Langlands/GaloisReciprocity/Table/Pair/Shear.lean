module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Shift.Fix

/-!
# Shear action gives shift and table reading

Interpret the `back` bounds in any diagram having the indicated shift law at
its target, with a full controller. Thus the table works uniformly in all
the needed diagrams.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]
variable {p : Pair L W}
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {r : Label L M}

variable {Y : Type} [CompleteLattice Y] [Ranked Y]

/-- The target row is shifted sectorwise under a shear coming from
an acting side, the controller. -/
def Turns (row : Label Y M) (z : Label Y R) (t : M)
    (ctrl : BoundedLatticeHom L Y) (K : L ≃o L) : Prop :=
  ∃ j : Y ≃o Y, (∀ x, j (ctrl x) = ctrl (K x)) ∧
    ∀ a c, j (row.atom a ⊓ z.atom c) = row.atom (a + c • t) ⊓ z.atom c

omit [Ranked L] [Ranked Y] in
lemma Turns.hit {row : Label Y M} {z : Label Y R} {t : M}
    {ctrl : BoundedLatticeHom L Y} {K : L ≃o L}
    (h : Turns row z t ctrl K) (a c) (x : L)
    (hx : row.atom (a + c • t) ≤ ctrl x) :
    row.atom a ⊓ z.atom c ≤ ctrl (K.symm x) := by
  obtain ⟨j, hj, hturn⟩ := h
  rw [← j.le_iff_le, hj, K.apply_symm_apply, hturn]
  exact inf_le_left.trans hx

variable [Finite R] [Finite M]

omit [Ranked L] in
lemma Turns.pull_split {row : Label Y M} {z : Label Y R} {t : M}
    {ctrl : BoundedLatticeHom L Y} {K : L ≃o L}
    (h : Turns row z t ctrl K) (comm : row.Comm z) {x : L}
    (s : row.Splits (ctrl x)) (c : z.Splits (ctrl x)) :
    row.Splits (ctrl (K.symm x)) := by
  obtain ⟨j, hj, hturn⟩ := h
  intro b
  let y := ctrl (K.symm x)
  have jy : j y = ctrl x := by unfold y; rw [hj, K.apply_symm_apply]
  change (y ⊓ row.cell b) ⊔ (y ⊓ row.cell bᶜ) = y
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  rw [← j.le_iff_le, map_sup, map_inf, map_inf, jy]
  refine c.test (fun d => (s.inf (comm.atom d)).test (fun a => ?_))
  have htest (b') (hb : a - d • t ∈ b') :
      ctrl x ⊓ z.atom d ⊓ row.atom a ≤ ctrl x ⊓ j (row.cell b') := by
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    calc
      _ ≤ row.atom a ⊓ z.atom d := le_inf inf_le_right (inf_le_left.trans inf_le_right)
      _ = j (row.atom (a - d • t) ⊓ z.atom d) := by rw [hturn, sub_add_cancel]
      _ ≤ _ := j.monotone (inf_le_left.trans (row.atom_le hb))
  by_cases hb : a - d • t ∈ b
  · exact (htest b hb).trans le_sup_left
  · exact (htest bᶜ hb).trans le_sup_right

variable [RankCC L]

/-- Extraction from shears. For support maximal in span-size and by inclusion,
pick a transverse direction then shear to realize `Shift`. -/
theorem extraction [Nontrivial L]
    (k : p.Optimal) (d : p.Diagonal r)
    (spare : ∀ B, p.Feasible r B → ∃ t, Spare R B t)
    (z : Label W R) (s_lo : ∀ x, z.Splits (p.lo x)) (s_hi : ∀ x, z.Splits (p.hi x))
    (K : M → L ≃o L)
    (turn_lo : ∀ t, Turns (r.push p.lo) z t p.hi (K t))
    (turn_hi : ∀ t, Turns (r.push p.hi) z t p.lo (K t)) :
    ∃ B u, p.Band r B u ∧
      (∀ a, u ⊓ r.atom a ≠ ⊥ → a ∈ B) ∧
      ∃ (t : M) (table : B → B → R),
        (∀ a b, table a b = table b a) ∧ size R (Set.range table) ≤ size R B ∧
        ∀ a b : B, ∀ c : R,
          u ⊓ r.atom b ⊓ (K t).symm (p.hull (r.atom (a.val + c • t))) ≠ ⊥ →
          table a b = c := by
  let sets := {B | p.Feasible r B}
  obtain ⟨A, hA⟩ := Set.Finite.exists_maximalFor (size R) sets sets.toFinite
    ⟨∅, ⊤, p.band_top _⟩
  obtain ⟨B, hAB, hB⟩ := sets.toFinite.exists_le_maximal hA.1
  have small (C) (hC : p.Feasible r C) : size R C ≤ size R B := by
    have h : size R C ≤ size R A :=
      (le_total _ _).elim id (hA.2 hC)
    exact h.trans (Nat.card_le_card_of_injective _
      (Submodule.inclusion_injective (Submodule.span_mono hAB)))
  obtain ⟨t, sp⟩ := spare B hB.1
  have commLo : (r.push p.lo).Comm z := Label.Comm.symm (fun _ => s_lo _)
  have commHi : (r.push p.hi).Comm z := Label.Comm.symm (fun _ => s_hi _)
  let g : Shift R p r t :=
    { center := z
      back := fun a => (K t).symm (p.hull (r.atom a))
      split_lo := s_lo
      split_hi := s_hi
      splitBack_lo := fun a => (turn_hi t).pull_split commHi
        (by rw [k.hull_flat]; exact (k.support_splits d a).push _) (s_lo _)
      splitBack_hi := fun a => (turn_lo t).pull_split commLo
        ((k.hull_flat _).switch r (k.support_splits d a)) (s_hi _)
      law_lo := fun a c => (turn_lo t).hit a c _ (k.hull_contains _)
      law_hi := fun a c => (turn_hi t).hit a c _ (by
        rw [k.hull_flat]; exact p.hi_mono (k.le_hull _))
      feasible := fun {x} hx _ yes => by
        have hn : K t x ≠ ⊥ := fun e => hx ((K t).injective (by rw [map_bot, e]))
        exact k.feasible d hn (fun a ha => (K t).le_symm_apply.mp (yes a ha))
    }
  obtain ⟨u, hu, rest⟩ := g.extract k d sp small hB.1
  exact ⟨B, u, hu, (fun a ha =>
    hB.2 (k.feasible_insert d hu ha) (Set.subset_insert _ _) (Set.mem_insert _ _)), t, rest⟩

end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
