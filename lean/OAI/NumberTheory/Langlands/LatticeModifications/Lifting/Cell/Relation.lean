module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Relations describing differentials

At a differential cell between `ker f` and `coker g`, we consider
pairs (x,y) with x in that kernel, sent to the class of y.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell

open scoped Ac

variable {D : Ac.{0}} [Abel D] {U X Y X' Y' : D} {f : Mor X X'} {g : Mor Y' Y}

@[expose] def Rel (c : Cell f g) (x : El X) (y : El Y) : Prop :=
  ∃ k, c.i k = x ∧ c.d k = c.p y

lemma spec_iff (c : Cell f g) (x : Mor U X) (y : Mor U Y) :
    c.Spec x y ↔ ∀ u, c.Rel (x u) (y u) := by
  constructor
  · rintro ⟨k, rfl, e⟩ u
    exact ⟨k u, by simp, by rw [← Mor.seq_apply, e, Mor.seq_apply]⟩
  · intro h
    have le : x.range ≤ c.i.range := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨k, e, _⟩ := h u
      exact ⟨k, e⟩
    obtain ⟨a, rfl⟩ := c.mono.exists_lift x le
    refine ⟨a, rfl, Mor.ext fun u => ?_⟩
    obtain ⟨k, e, h⟩ := h u
    rw [Mor.seq_apply] at e
    rw [Mor.seq_apply, Mor.seq_apply, ← c.mono e, h]

/-- A linear relation describes a cell if its domain and indeterminacy
are as prescribed. -/
lemma of_relation (R : El X → El Y → Prop) (left : Mor U X) (right : Mor U Y)
    (span : ∀ x y, R x y ↔ ∃ u, left u = x ∧ right u = y)
    (dom : ∀ x, (∃ y, R x y) ↔ f x = 0)
    (indet : ∀ y, R 0 y ↔ y ∈ g.range) :
    ∃ c : Cell f g, ∀ x y, c.Rel x y ↔ R x y := by
  have all (u) : R (left u) (right u) := (span ..).mpr ⟨_, rfl, rfl⟩
  obtain ⟨k, e⟩ := f.ker.incl_monic.exists_lift left (by
    rw [Sb.range_incl]
    rintro _ ⟨u, rfl⟩
    exact (dom _).mp ⟨_, all u⟩)
  have eq (u) : f.ker.incl (k u) = left u := by rw [← Mor.seq_apply, e]
  have epi : k.Epic := by
    intro b
    obtain ⟨_, r⟩ := (dom _).mpr (f.ker.incl_mem b)
    obtain ⟨u, l, _⟩ := (span ..).mp r
    exact ⟨_, f.ker.incl_monic ((eq u).trans l)⟩
  have le : k.ker ≤ (right ≫ₐ g.range.proj).ker := by
    intro u (h : k u = 0)
    change (right ≫ₐ g.range.proj) u = 0
    rw [Mor.seq_apply, Sb.proj_eq_zero, ← indet]
    simpa [← eq, h] using all u
  obtain ⟨d, de⟩ := epi.exists_desc _ le
  have sq (u) : d (k u) = g.range.proj (right u) := by rw [← Mor.seq_apply, de, Mor.seq_apply]

  refine ⟨.std d, fun x y => ?_⟩
  rw [span]
  change (∃ b, f.ker.incl b = x ∧ d b = g.range.proj y) ↔ _
  constructor
  · rintro ⟨b, rfl, h⟩
    obtain ⟨u, rfl⟩ := epi b
    have r : R 0 (y - right u) := by
      rw [indet, ← Sb.proj_eq_zero, Mor.map_sub, ← h, sq, sub_self]
    obtain ⟨v, l, r⟩ := (span ..).mp r
    exact ⟨v + u, by simp [l, eq], by simp [r]⟩
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨_, eq u, sq u⟩


variable [Measured D]

lemma left_rank (c : Cell f g) (a : Mor U X)
    (h : ∀ x, c.Rel x 0 ↔ x ∈ a.range) :
    (len D).rk a + (len D).rk c.d + (len D).rk f = len D X := by
  have eq : a.range = c.i.push c.d.ker := by
    ext x
    rw [← h, Rel, Mor.mem_push]
    simp only [Mor.map_zero, Mor.mem_ker, and_comm]
  rw [Length.rk, eq, (len D).sb_push_monic c.mono, (len D).ker_add_rk,
    ← (len D).rk_monic c.mono]
  exact (len D).rk_add c.ker

lemma right_rank (c : Cell f g) (a : Mor Y U)
    (h : ∀ y, (∃ x, c.Rel x y) ↔ a y = 0) :
    (len D).rk c.d + (len D).rk g + (len D).rk a = len D Y := by
  have eq : a.ker = c.p.pull c.d.range := by
    ext y
    rw [Mor.mem_ker, ← h]
    exact ⟨fun ⟨_, k, _, e⟩ => ⟨k, e⟩, fun ⟨k, e⟩ => ⟨_, k, rfl, e⟩⟩
  rw [← (len D).ker_add_rk a, eq, (len D).sb_pull, c.epi.range, inf_top_eq,
    ← c.coker.range]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell
