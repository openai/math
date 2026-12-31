module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Patch for contact

Common geometry, one distinguished color, and target stock for the
lower stencil estimate. Contact measured at specified velocities,
e.g., onset speeds of that distinguished color.
`Patch.Covers`: the station has this limit
geometry (and common geometry on the pair), enough stock of each
color from a single Micro regime, and no other slots. A little
stock deficit is allowed (`δ`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

/-- Data for a link at fixed widths and limiting geometry. -/
structure Patch (l : S.Scope p) where
  base : ℕ
  arm : ℕ
  q : l.Quake
  face : Supply.Face
  color : Supply.Col → S.clock.Color
  width : Supply.Col → ℝ
  hub : S.clock.Color
  w : S.clock.Panel → ℝ := S.clock.speed hub

namespace Patch
variable {l : S.Scope p} (L : Patch l)

abbrev slots : Finset ℕ := {L.base, L.arm}

/-- Aggregate polar lengths with the target stock. -/
def polar : S.clock.Jump → ℝ :=
  fun i => ∑ a ∈ L.face, L.width a * S.clock.len (L.color a) i

/-- Target contact volume, before multiplying by area and scanner density. -/
def volume (j : ℝ) : ℝ :=
  S.clock.contact L.w (S.clock.signed (S.clock.span L.polar)) j

open Classical in
def hubWidth (z : ℕ) : ℝ :=
  ∑ a ∈ L.face, if a.1 = z ∧ L.color a = L.hub then L.width a else 0

/-- Upper endpoint of aperture interval for the lower estimate. -/
def aperture : ℝ :=
  S.clock.fuel L.hub L.w * min (L.hubWidth L.base) (L.hubWidth L.arm)

/-- Assumptions for a patch. Not required to be realized by any station. -/
structure Fit : Prop where
  panels : 0 < S.clock.totalDim
  positive (i : S.clock.Panel) : 0 < S.clock.dim i
  ne : L.base ≠ L.arm
  legal : L.q.Legal
  ordinary : L.q.shape.Ordinary
  standard : L.q.Standard
  slot : ∀ a ∈ L.face, a.1 ∈ L.slots
  nonneg : ∀ a ∈ L.face, 0 ≤ L.width a
  strict : ∀ a ∈ L.face, S.clock.Strict (L.q.shape.order false) (L.color a)
  spread : ∀ a ∈ L.face, S.clock.Spread (Real.log p) (L.color a)
  hub : ∀ z ∈ L.slots, 0 < L.hubWidth z
  span : S.clock.Spans p (L.q.shape.order false) L.hub L.w

def Rational : Prop :=
  ∀ i, ∃ r : ℚ, (r : ℝ) = L.w i

variable {I : Type*} {y : ℕ → S.QuakeShape}

/-- Part of the station designated as stock for the patch, using
the same Micro, and with limiting colors matching the patch. -/
structure Stocked (δ : ℝ) (r : Station I l y) (core : Badges) : Prop where
  micro : ∀ b ∈ core, ∀ a ∈ core, ∀ i, r.micro i b = r.micro i a
  color : ∀ b ∈ core, r.s0.color b.col = L.color b.col
  bound : ∀ a ∈ L.face, (1 - δ) * L.width a ≤
    ∑ b ∈ core, if b.col = a then (r.x b).width else 0

/-- A station (also ask validity) to which a patch estimate applies. -/
structure Covers (δ : ℝ) (r : Station I l y) (A : Badges) : Prop where
  slots : A.slots = L.slots
  limit : ∀ z ∈ L.slots, r.v0.quake z = L.q
  pair : ∀ i, (r.v i).quake L.base = (r.v i).quake L.arm
  stock : ∃ core ⊆ A, L.Stocked δ r core

variable {L}

lemma Fit.occurs (h : L.Fit) {z} (hz : z ∈ L.slots) :
    ∃ a ∈ L.face, a.1 = z ∧ L.color a = L.hub ∧ 0 < L.width a := by
  classical
  have pos := h.hub z hz
  unfold hubWidth at pos
  by_contra! hn
  refine pos.not_ge (Finset.sum_nonpos fun a ha => ?_)
  split
  · rename_i e
    exact hn a ha e.1 e.2
  · exact le_rfl

lemma Fit.budget_pos (h : L.Fit) : 0 < S.clock.linkBudget L.hub := by
  obtain ⟨a, ha, _, e, _⟩ := h.occurs (Finset.mem_insert_self ..)
  rw [← e]
  exact (h.strict a ha).basic.linkBudget_pos

lemma Fit.aperture_pos (h : L.Fit) : 0 < L.aperture :=
  mul_pos (by
    refine S.clock.fuel_pos h.span.native.pos ?_
    obtain ⟨a, ha, _, e, _⟩ := h.occurs (Finset.mem_insert_self ..)
    rw [← e]
    exact (h.strict a ha).basic.onset_slack_pos)
    (lt_min (h.hub _ (by simp [slots])) (h.hub _ (by simp [slots])))

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Link
