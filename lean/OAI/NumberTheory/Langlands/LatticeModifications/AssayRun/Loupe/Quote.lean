module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-!
# Era prices in a fixed-design trial

At each year a leading-term price. The MS unit d_A (computed
here in leading-term conventions) is the boost of the fastest
times all the chip costs. There is a passive scaling for each
chip, the inverse of its cost. Multiplying d_A by these passive
factors gives **exactly** the boost of the fastest. We compare
with the literal gauge of a marker when its chips are fastest
in their respective slots.

Here pointwise. For simultaneous coverage and exchange to
exact masses and measures see the companion file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply

variable {I Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {L : Loupe I} {i : I} {A : Badges} {v : ℕ → Badge}

namespace Loupe

section

variable (L i)

def speed (b : Badge) := b.chip.speed (L.microscope b i)

/-- The fastest badges in the word, slotwise. -/
def First (A : Badges) (v : ℕ → Badge) : Prop :=
  ∀ z ∈ A.slots, v z ∈ A.atSlot z ∧
    ∀ b ∈ A.atSlot z, b ≠ v z → L.speed i b < L.speed i (v z)

variable (q : Gears) (A : Badges) (s : Schedule c) (v : ℕ → Badge)

/-- The rank unit at the word. -/
def rankUnit :=
  (L.letters A i).forget.unit q s Badge.chip (L.letters A i).micro

/-- Product of boost factors from a slotwise-fastest vector. -/
def gauge :=
  ∏ z ∈ A.slots,
    q.boost c.totalDim (s.ratio (v z)) (v z).chip (L.microscope (v z) i)

def costs := ∏ b ∈ A, q.cost b.chip (L.microscope b i)

end

lemma costs_pos : ∀ q A, 0 < L.costs i q A :=
  fun q _ => Finset.prod_pos fun _ _ => q.cost_pos ..

lemma rankUnit_pos (q : Gears) (s : Schedule c) :
    0 < L.rankUnit i q A s :=
  Badges.unit_pos ..

lemma gauge_pos (q : Gears) (s : Schedule c) :
    0 < L.gauge i q A s v :=
  Finset.prod_pos fun _ _ => q.boost_pos _ _ _ (s.ratio_pos _)

/-- leading-term version of force:dA. -/
lemma unit_eq (h : L.First i A v) (q : Gears) (s : Schedule c) :
    L.rankUnit i q A s = L.gauge i q A s v * L.costs i q A := by
  rw [rankUnit, forget_letters, Badges.unit, costs,
    ← Finset.prod_fiberwise_of_maps_to
      (g := Badge.slot) (t := A.slots) (fun _ hb => Finset.mem_image_of_mem _ hb),
    gauge, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z hz => ?_
  obtain ⟨mem, faster⟩ := h z hz
  have μ (b : Badge) (hb : b ∈ A.atSlot z) :
      (L.letters A i).micro b = L.microscope b i :=
    Sigils.micro_withZoom _ _ (Badges.mem_atSlot.mp hb).1
  rw [q.unit_eq _ _ _ _ mem, μ _ mem]
  · congr 1
    refine Finset.prod_congr ?_ fun b hb => ?_
    · ext b; rw [Badges.mem_atSlot, Finset.mem_filter]
    rw [μ b (Badges.mem_atSlot.mpr (Finset.mem_filter.mp hb))]
  · intro b hb hne
    rw [μ _ mem, μ b hb]
    exact faster b hb hne

lemma ribbon_eq (q : Fuel) :
    q.ribbon (L.letters A i) = (L.costs i q.gears A)⁻¹ :=
  q.ribbon_withZoom ..

lemma passive_factor (h : L.First i A v) (q : Fuel) (s : Schedule c) :
    q.ribbon (L.letters A i) * L.rankUnit i q.gears A s = L.gauge i q.gears A s v := by
  rw [unit_eq h, ribbon_eq, mul_comm, mul_assoc, mul_inv_cancel₀ (costs_pos ..).ne', mul_one]

variable {m : Marker} (q : Gears) (s : Schedule c)

lemma marker_of (scale : Scale) (slots : m.slots = A.slots)
    (h : ∀ z ∈ A.slots,
      scale.factor (m.token z) =
        q.boost c.totalDim (s.ratio (v z)) (v z).chip (L.microscope (v z) i)) :
    scale.unit m = L.gauge i q A s v := by
  rw [Scale.unit, Marker.word, Finset.prod_image, gauge]
  · rw [slots]
    exact Finset.prod_congr rfl h
  · exact fun _ _ _ _ e => congrArg Token.slot e

lemma marker_eq (slots : m.slots = A.slots)
    (T : Tray) (zoom : ∀ z ∈ A.slots, T.badgeZoom (m.badge z) = L.zoom i (m.badge z)) :
    ((Fuel.mk c.totalDim q).scale s T).unit m = L.gauge i q A s m.badge := by
  refine marker_of _ _ _ slots fun z hz => ?_
  rw [Fuel.factor_eq, ← m.badge_markBadge]
  have μ : T.micro (m.badge z) = L.microscope (m.badge z) i :=
    congrArg zoomMicro (zoom z hz)
  rw [μ]

end Loupe

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
