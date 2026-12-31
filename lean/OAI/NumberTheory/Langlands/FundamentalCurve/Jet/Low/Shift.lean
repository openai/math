module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Tile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Through
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Zoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost

/-!
# Shifting a floor across widths on localized steps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {u v : ℝ}

local notation:max "S" => l.slots

variable {a' b' : Profile G} {p : Nat.Primes} {σ : P.Eval p → G}
local notation:max "ϖ" => P.place p

structure Radiant (l : t.Label G) (i : Box L) (f : Profile G) : Prop extends Desk l i f where
  firm {a : Profile G} : l.Regular a → Firm l a
  depth : t.Depth
  validAt : ∃ p σ, l.ValidAt p σ

namespace Radiant

variable [Ambient R] (r : Radiant l i f)
include r

theorem inf (k : l.SlotOK v a) (box : a ≤ i.profile) (reg : l.Regular b) :
    l.SlotOK v (a ⊓ b) := by
  exact ⟨r.firm (k.regular.inf r.valid r.tvalid reg),
    .inr ⟨i, inf_le_left.trans box⟩⟩

theorem mirror (j : Box L) (t' : Tile l i f a b)
    (cover : Function.support (b - a) ⊆ {x | i.profile x ≤ j.profile x}) :
    Mirror l i a b (a ⊓ j.profile) (b ⊓ j.profile) := by
  have ab := (t'.pair 0).le
  have k : l.SlotOK 0 j.profile := r.slots.valid.ok_box j 0
  have box := t'.le.trans r.box
  refine ⟨r.slots,t'.pair, fun w => ?_, box, zoom_eq i j ab box cover, ?_⟩
  · exact ⟨r.inf (t'.pair w).left (ab.trans box) k.regular,
      r.inf (t'.pair w).right box k.regular, inf_le_inf_right _ ab⟩
  · rw [← inf_assoc, inf_eq_left.mpr ab]


theorem shift (u w K : ℝ) :
    ∃ k, ∀ v, ∀ z ∈ tsupport f, ∀ᶠ q in Profile.edge (Steps l f) z,
      Tile l i f q.1 q.2 → ∀ c, Floor ((S).grade u q.1 q.2) K c →
      Floor ((S).grade v q.1 q.2) ((v-w)*scale z-k) c := by
  obtain ⟨p,_,h⟩ := r.validAt
  obtain ⟨m,b⟩ := IsCompact.bddAbove_image f.hasCompactSupport
    (f := fun z => (u + i.age * logPrime p - w) * scale z) (by fun_prop)
  let k := m + 1 - K
  refine ⟨k, fun v z hz => ?_⟩
  obtain ⟨j,U,lo,hi⟩ := zoom i p z (v-u) ((v-w)*scale z-k-K) (by
    dsimp [k]
    linarith only [show (u + i.age * logPrime p - w) * scale z ≤ m from b ⟨z,hz,rfl⟩])
  filter_upwards [Profile.edge_support _ U] with q cover t' c low
  have r' := r.mirror j t' cover
  rcases le_total u v with le|le
  · have d := (r'.shallow h r.depth le (j := j) inf_le_right).1
    have pos : 0 ≤ j.lowerDepth p (v-u) :=
      mul_nonneg (le_max_right ..) j.band.lower_pos.le
    apply LowStrike.weaken (LowStrike.forward (Beam.iso r.slots h.mem (r'.big u) le) pos low d)
    rw [h.tape.places.weight h.mem]
    linarith only [lo]

  · have d := (r'.shallow h r.depth le (j := j) inf_le_right).2
    have pos := j.upperDepth_nonneg p (sub_nonneg.mpr le)
    apply LowStrike.weaken (LowStrike.backward (Beam.iso r.slots h.mem (r'.big v) le) pos low d)
    rw [h.tape.places.weight h.mem]
    rw [neg_sub] at hi
    linarith only [hi]

end Radiant

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
