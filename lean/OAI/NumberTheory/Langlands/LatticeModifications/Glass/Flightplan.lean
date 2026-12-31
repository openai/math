module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater

/-!
# Ascent-flight plan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Role FieldSetup

variable {Z L : Finset ℕ} {α : Type} [Fintype α] {D : Program} {B : ℝ}

/-- The neighbor payment at each direction. -/
def rent {η T H E : ℝ} (c : Course α η B T H E) (s : Stroke α) :=
  s.elim B fun d => d.elim c.below c.above

/-- A single ascent by all slots. Each has lead ('rises') and lag T;
they are ordered so that slots on the right can start ahead of the lag paid
by previous slots. -/
structure Flightplan (α : Type) [Fintype α]
    (η : Z → ℝ) (D : Program) (ρ : ℝ → ℝ) where
  B : ℝ
  T : Z → ℝ
  price : Stop α → ℝ
  path (k) : Course α (η k) B (T k) D.H D.E
  cover (k s) : rent (path k) s ≤ price ((k : ℕ), s)
  fit (k : Z) (s) : price (k, s) ≤ D.H
  rises (k) : (path k).rises ≤ D.H
  order (k j) : k < j → T k ≤ (path j).rises
  safe (k) : ∀ g ∈ D.keys.notes, 0 < g → (path k).Enough (ρ g) (D.far g)

namespace Flightplan

variable {η : Z → ℝ} {ρ : ℝ → ℝ} (p : Flightplan α η D ρ)

lemma price_bound : ∀ s ∈ stops Z, p.price s ≤ D.H :=
  fun s h => p.fit ⟨s.1, (stop_mem s).mp h⟩ s.2

def restrict (l : L ⊆ Z) : Flightplan α (fun k => η (liftSlot l k)) D ρ where
  B := p.B
  T k := p.T (liftSlot l k)
  price := p.price
  path k := p.path (liftSlot l k)
  cover k := p.cover (liftSlot l k)
  fit k := p.fit (liftSlot l k)
  rises k := p.rises (liftSlot l k)
  order k j := p.order (liftSlot l k) (liftSlot l j)
  safe k := p.safe (liftSlot l k)

structure Allows (a b : ℝ) : Prop where
  start : a ≤ D.H
  stop : b ≤ D.H
  early (k) : a ≤ (p.path k).rises
  late (k) : p.T k ≤ b

lemma Allows.splice {p : Flightplan α η D ρ} {a b} (h : p.Allows a b)
    {R : Finset ℕ} (l : L ⊆ Z) (r : R ⊆ Z)
    (nl : L.Nonempty) (order : ∀ i ∈ L, ∀ j ∈ R, i < j) :
    ∃ m, (p.restrict l).Allows a m ∧ (p.restrict r).Allows m b := by
  have : Nonempty ↥L := nl.to_subtype
  obtain ⟨k, -, hi⟩ := Finset.univ.exists_max_image (p.restrict l).T Finset.univ_nonempty
  exact ⟨_, ⟨h.start, (p.path (liftSlot l k)).TH, fun i => h.early (liftSlot l i),
    fun i => hi i (Finset.mem_univ i)⟩,

    ⟨(p.path (liftSlot l k)).TH, h.stop,
      fun j => p.order (liftSlot l k) (liftSlot r j) (order _ k.2 _ j.2),
      fun j => h.late (liftSlot r j)⟩⟩

end Flightplan

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
