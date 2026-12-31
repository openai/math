module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Demand

/-!
# Relative cell extensions

A site records the moves in a small-object-style argument with two variants:
* extensions satisfying `free`, whose lifting is required asymmetrically
  against *all* squares;
* a set of cells, not necessarily satisfying `free`, with a condition on
  the data on the cell, defined via the structure map to a fixed test object T.

A map built by these moves has a relative lifting property `Built`, preserved under
continuous transfinite composition. Both lifting properties only concern provision
of fillers (full faithfulness for seals will also be reduced to such a property).

These are properties *of maps*, not functorial filling operations.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell

open CategoryTheory

universe u

variable {C : Type u} [Category.{0} C]

/-- A relative cell-building site in a category over T. -/
structure Site (T : C) where
  I : Type
  A : I → C
  B : I → C
  tile (i) : A i ⟶ B i
  ok (i) : (B i ⟶ T) → Prop
  free {K L : C} : (K ⟶ L) → Prop

namespace Site

variable {T : C} (s : Site T)
variable {Y K L M : C}

@[expose] def FreeRLP (p : Demand Y) : Prop :=
  ∀ ⦃A B⦄ (f : A ⟶ B), s.free f → ∀ b, Lifts f p b

/-- Relative cell lifting hypothesis localized at a fixed bottom arrow b. -/
@[expose] def LocalRLP (t : L ⟶ T) (p : Demand Y) (b : L ⟶ Y) : Prop :=
  ∀ i (u : s.B i ⟶ L), s.ok i (u ≫ t) → Lifts (s.tile i) p (u ≫ b)

@[expose] def Built (k : K ⟶ L) (t : L ⟶ T) : Prop :=
  ∀ ⦃Y⦄ (p : Demand Y), s.FreeRLP p → ∀ b, s.LocalRLP t p b → Lifts k p b

theorem built_free (k : K ⟶ L) (h : s.free k) (t : L ⟶ T) : s.Built k t :=
  fun _ _ hf _ _ => hf k h _

variable {s}

theorem LocalRLP.pre {p : Demand Y} {t : L ⟶ T} {b : L ⟶ Y}
    (h : s.LocalRLP t p b) (k : K ⟶ L) : s.LocalRLP (k ≫ t) p (k ≫ b) := by
  intro i u
  rw [← Category.assoc, ← Category.assoc]
  exact h _ _

theorem Built.comp {k : K ⟶ L} {l : L ⟶ M} {t : M ⟶ T}
    (hk : s.Built k (l ≫ t)) (hl : s.Built l t) : s.Built (k ≫ l) t := by
  intro Y p hf b hb
  exact Lifts.comp (hk p hf _ (hb.pre l)) (hl p hf b hb)

variable (s)

/-- Every permitted cell extends after the transition. -/
@[expose] def Saturates (k : K ⟶ L) (t : L ⟶ T) : Prop :=
  ∀ i (c : s.B i ⟶ T), s.ok i c → ∀ a : s.A i ⟶ K,
    a ≫ k ≫ t = s.tile i ≫ c → ∃ u, s.tile i ≫ u = a ≫ k ∧ u ≫ t = c

theorem Saturates.post {s} {k : K ⟶ L} (l : L ⟶ M) (t : M ⟶ T)
    (hk : Saturates s k (l ≫ t)) : Saturates s (k ≫ l) t := by
  intro i c hc a h
  rw [Category.assoc k] at h
  obtain ⟨u,h1,h2⟩ := hk i c hc a h
  exact ⟨u ≫ l,by rw [← Category.assoc,h1,Category.assoc],
    (Category.assoc ..).trans h2⟩

end Site

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell
