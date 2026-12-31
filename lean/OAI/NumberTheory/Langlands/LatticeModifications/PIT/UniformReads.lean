module

import Mathlib.Data.Rat.Encodable
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Samples
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Uniform sampling at ordinary width

Countable tests can sample uniformly if they read pointwise at every admissible
word sequence (without trim). An application of saturation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Pillar Supply

variable {I : Type}

section
variable {U : UFrame I} {J K : Type*} {X : I → Type*}

/-- Saturation in covering form. Suppose a region is a countable intersection
of internal sets, and a countable family of internal sets covers it. Then
a finite subfamily covers it; here formulated with a directed family indexed by
finite subsets. -/
theorem uniform_sample [U.CI] [Countable J] [Countable K] [∀ i, Nonempty (X i)]
    (D : K → ∀ i, X i → Prop) (P : Finset J → ∀ i, X i → Prop)
    (mono : ∀ s t, s ⊆ t → ∀ i x, P s i x → P t i x)
    (h : ∀ x : ∀ i, X i, (∀ k, ∀ᶠ i in U.f, D k i (x i)) → ∃ s, ∀ᶠ i in U.f, P s i (x i)) :
    ∃ s, ∀ x : ∀ i, X i, (∀ k, ∀ᶠ i in U.f, D k i (x i)) → ∀ᶠ i in U.f, P s i (x i) := by
  classical
  by_contra! hbad
  let Q (i : I) (k : K ⊕ Finset J) (x : X i) :=
    k.elim (fun k => D k i x) (fun s => ¬P s i x)
  have step (w : Finset (K ⊕ Finset J)) : ∀ᶠ i in U.f, ∃ x, ∀ k ∈ w, Q i k x := by
    obtain ⟨x, dx, bad⟩ := hbad (w.biUnion (Sum.elim (fun _ => ∅) id))
    have : ∀ᶠ i in U.f, ∀ k ∈ w, Q i k (x i) := by
      rw [eventually_all_finset]
      rintro (k|s) m
      · exact dx _
      · filter_upwards [bad] with i hi using
          mt (mono s _ (Finset.subset_biUnion_of_mem (Sum.elim (fun _ => ∅) id) m) i (x i)) hi
    exact this.mono fun _ z => ⟨_, z⟩
  obtain ⟨x, hx⟩ := U.saturation (P := Q) step
  obtain ⟨s, hs⟩ := h x (fun k => hx (.inl k))
  obtain ⟨i, yes, no⟩ := (hs.and (hx (.inr s))).exists
  exact no yes

end

/-- Internal predicates defining the ordinary-width locus without trim. -/
def Station.ordCondition (s : Station I) (x : Qty) (k : Col × ℚ)
    (i : I) (p : Tokens × Marker) : Prop :=
  s.F.White x ∧ s.F.supports x ∧ s.F.supports p.1.width ∧ x ≤ p.1.width ∧
  (0 < k.2 → p.1.width k.1 ≤ x k.1 + s.pad + k.2) ∧
  p.1 ⊆ (s.K i).tokens ∧ p.1.Fits s.F ∧
  ((s.K i).Marked p.1 p.2 ∧ p.2.slots = s.F.slots) ∧
  s.Gate p.2 ∧ p.1.Plain

variable {s : Station I} {x : Qty} {A : I → Tokens} {m : I → Marker}

theorem ordMark_wild_iff :
    OrdMark s.wild x A m ↔
      ∀ k, ∀ᶠ i in s.U.f, s.ordCondition x k i (A i, m i) := by
  simp only [Station.ordCondition, eventually_and, eventually_const]
  constructor
  · intro h k
    refine ⟨h.white, h.width.supports, h.width.current, h.width.le, ?_,
      h.allowed.valid, h.allowed.fits, eventually_and.mp h.marked, h.gate, h.plain⟩
    by_cases z : 0 < k.2
    · exact (h.width.upper k.1 _ z).mono fun _ hi _ => hi
    · simp [z]
  · intro h
    obtain ⟨a, b, c, d, _, e, f, g, H, l⟩ := h default
    exact ⟨⟨a, ⟨b, c, d, fun r δ hδ =>
      (h (r, δ)).2.2.2.2.1.mono fun _ hi => hi hδ⟩, ⟨e, f⟩, eventually_and.mpr g, H, trivial⟩, l⟩

/-- Uniformity lemma for ordinary marks (no trim). -/
theorem ordMark_uniform [s.U.CI] {J : Type*} [Countable J]
    (P : Finset J → I → Tokens → Marker → Prop)
    (mono : ∀ r t, r ⊆ t → ∀ i a k, P r i a k → P t i a k)
    (h : ∀ A m, OrdMark s.wild x A m → ∃ t, ∀ᶠ i in s.U.f, P t i (A i) (m i)) :
    ∃ t, ∀ A m, OrdMark s.wild x A m → ∀ᶠ i in s.U.f, P t i (A i) (m i) := by
  obtain ⟨t, ht⟩ := uniform_sample (U := s.U) (s.ordCondition x)
    (fun t i p => P t i p.1 p.2)
    (fun _ _ l i p => mono _ _ l i p.1 p.2)
    (fun p hp => h (p · |>.1) (p · |>.2) (ordMark_wild_iff.mpr hp))
  exact ⟨t, fun A m z => ht (fun i => (A i, m i)) (ordMark_wild_iff.mp z)⟩

variable {M : Machine I} {p : Lamps M}

namespace Holders

variable {J : Type*} {h : Holders p} {P : h.Panel} {F : J → h.Panel}

set_option backward.isDefEq.respectTransparency.types false in
/-- Uniform sampling from pointwise reads on untrimmed words. -/
theorem sampled_of_reads [s.U.CI] [Countable J]
    (k : ∀ A m, OrdMark s.wild x A m →
      Reads (h.cash s m) (P.on A) (fun j => (F j).on A)) :
    h.Sampled s x P F := by
  intro ε he
  obtain ⟨t, ht⟩ := ordMark_uniform (s := s) (x := x) (J := J)
    (fun r i a m => gap (r.inf fun j => (F j).cut i a) (P.cut i a) /
      (h.cash s (fun _ => m)).unit i ≤ ε)
    (fun _ _ le i _ m hi => le_trans
      (div_le_div_of_nonneg_right
        (gap_mono_left (Finset.inf_mono le) _)
        (mul_pos (h i).pos ((s.s i).unit_pos m)).le) hi)
    (fun A m z => k A m z ε he)
  exact ⟨t, fun A m z => ht A m z.wild⟩

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
