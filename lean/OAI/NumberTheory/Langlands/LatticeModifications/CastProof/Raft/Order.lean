module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Raft.Branch

/-!
# Cell order
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open _root_.CategoryTheory AG Space Fix Comb _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X Y : Space k}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {a : X ⟶ torus p k n E} {D F : E → Fin n → ℤ} {u v : List (Step n E)} {s : Step n E}
  {f : Y ⟶ X}

namespace Raft
open Step

variable (D F s)

lemma onto (t) (h : t.card = s.grRank) : ∃ I, s.grSet I = t := by
  have := s.rank_le
  cases b : s.down
  · exact ⟨⟨tᶜ, by simp [Finset.card_compl, h, grRank, b]; omega⟩, by simp [grSet, b]⟩
  · exact ⟨⟨t, by simp [h, grRank, b]⟩, by simp [grSet, b]⟩

def before (I J : s.Idx) : Prop := Earlier (key D F s) (s.grSet I) (s.grSet J)

instance : IsStrictTotalOrder _ (before D F s) where
  irrefl _ := irrefl (r := Earlier (key D F s)) _
  trans _ _ _ := _root_.trans (r := Earlier (key D F s))
  trichotomous I J h h' := by
    have e := ((trichotomous_of (Earlier (key D F s)) _ _).resolve_left h).resolve_right h'
    apply Subtype.ext
    cases b : s.down <;> simpa [grSet, b] using e

abbrev span (I : s.Idx) := Nat.card (Splitting.Swap (key D F s) (s.grSet I))

lemma span_le (I : s.Idx) : span D F s I ≤ s.dim := by
  calc
    _ ≤ Nat.card (↥(s.grSet I) × ↥(s.grSet I)ᶜ) :=
      Nat.card_le_card_of_injective
        (fun x => (x.val.1, ⟨x.val.2, Finset.mem_compl.mpr x.property.1⟩))
        (fun x y e => Subtype.ext (by
          have h := congrArg (fun z => (z.1, z.2.val)) e
          exact h))
    _ = _ := by
      simp [Nat.card_eq_fintype_card, grSet_card, dim]
      cases b : s.down <;> simp [grRank, b, Nat.sub_sub_self s.rank_le, mul_comm]

variable {D s} [Finite E] [PerfectLocal p X] (q : Y ⟶ door a D s)

abbrev window (I : s.Idx) : Set Y.Pt :=
  ptMap q ⁻¹' (rib a D s).curtain s.grRank (s.grSet I)

lemma window_open (I) : IsOpen (window q I) :=
  (Splitting.curtain_open ..).preimage (continuous_ptMap _)

lemma window_cover (y : Y.Pt) : ∃ I, y ∈ window q I := by
  obtain ⟨t, h, e⟩ := (rib a D s).curtain_cover (ptMap q y)
  obtain ⟨i, rfl⟩ := onto s t h
  exact ⟨i, e⟩

lemma mem (I) (y : Y.Pt) :
    y ∈ stratum F q I ↔ y ∈ window q I ∧ ∀ J, before D F s J I → y ∉ window q J := by
  exact and_congr_right fun _ => ⟨fun h J => h _ (grSet_card s J), fun h t ht => by
    obtain ⟨J, rfl⟩ := onto s t ht
    exact h J⟩

end Raft
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
