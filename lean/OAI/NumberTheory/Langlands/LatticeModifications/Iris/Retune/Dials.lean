module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Luminous

/-!
# Changing knobs

The only knob affecting Lift and Gate visibility tests is the marker
gate. As long as its batch is at least the original one, visibility
transfers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Supply Peak

variable {I : Type}

structure Retune (s t : PIT.Station I) : Prop where
  ultra : s.U = t.U
  kit : s.K = t.K
  scale : s.s = t.s
  face : s.F = t.F
  batch : s.batch ≤ t.batch

namespace Retune
variable {s t : PIT.Station I} (p : Retune s t)
include p

lemma slots (X : Finset ℕ) : Retune (s.onSlots X) (t.onSlots X) :=
  ⟨p.ultra, p.kit, p.scale, congrArg (fun a => a.onSlots X) p.face, p.batch⟩

lemma gate {m} (h : t.Gate m) : s.Gate m :=
  fun z => p.batch.trans <| h (p.face ▸ z)

lemma unit : s.unit = t.unit := by
  funext m i
  exact congrArg (fun f => (f i).unit (m i)) p.scale

lemma amber {x A m} (h : Amber t x A m) : Amber s x A m := by
  constructor
  · constructor
    · rw [p.face]; exact h.white
    · rw [p.ultra, p.face]; exact h.approaches
    · rw [p.ultra, p.kit, p.face]; exact h.allowed
    · rw [p.ultra, p.kit, p.face]; exact h.marked
    · rw [p.ultra]; exact h.gate.mono fun _ => p.gate
    · rw [p.ultra]; exact h.spare
  · rw [p.ultra]; exact h.plain

lemma payload {x A} (h : Payload t x A) : Payload s x A where
  white := by rw [p.face]; exact h.white
  usage := by rw [p.ultra, p.kit, p.face]; exact h.usage
  approaches := by rw [p.ultra, p.face]; exact h.approaches

lemma valid {q : Call I} {X Y x y} (h : q.Valid t X Y x y) : q.Valid s X Y x y where
  finalMark := ⟨by rw [p.ultra, p.kit, p.face]; exact h.finalMark.toFinalMarker,
    by rw [p.ultra]; exact h.finalMark.gate.mono fun _ => p.gate⟩
  early :=
    ⟨by rw [p.ultra, p.kit, p.face]; exact h.early.valid,
     by rw [p.ultra]; exact h.early.gate.mono fun _ => p.gate,
     by rw [p.ultra]; exact h.early.spare⟩
  increment := (p.slots X).payload h.increment
  plain := by rw [p.ultra]; exact h.plain
  satellite := (p.slots Y).payload h.satellite
  inc_before := by rw [p.ultra, p.kit]; exact h.inc_before
  sat_before := by rw [p.ultra, p.kit]; exact h.sat_before

variable {M : Machine I} {L : Lamps M} {X Y : Finset ℕ} {H J : Qty}

lemma beaming {C : Type} [GeneralizedBooleanAlgebra C] {q : BeamTest L C}
    {Ω g a b} (h : Beaming s X Y H J q Ω g a b) :
    Beaming t X Y H J q Ω g a b := by
  intro n Y' hy
  obtain ⟨v,u,v'⟩ := h n Y' ((p.slots _).amber hy)
  rw [p.ultra, p.unit] at u
  refine ⟨v, u, ?_⟩
  intro m hm e x hx A hA
  rw [← p.ultra, ← p.unit]
  exact v' m (by rw [p.ultra, p.face]; exact hm.mono fun _ => And.imp_right p.gate)
    e x hx A ((p.slots _).amber hA)

lemma marquee
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {gross d f b} {test : ℝ → BeamTest L (Hill.Cell S)} {Ω}
    (h : Marquee s X Y H J gross d f b test Ω) :
    Marquee t X Y H J gross d f b test Ω :=
  fun a ha y hy δ hδ c hc nn pos => p.beaming <| h a ha y hy δ hδ c hc nn pos

variable {R : Turret}

lemma covers {A m} {f : Flare M R A} {P : Chromatic L R}
    (h : f.Covers P s m H) : f.Covers P t m H := by
  unfold Flare.Covers Locked at *
  rw [p.ultra, p.face, p.kit, p.unit] at h
  exact h

lemma flammable {P : Chromatic L R} {x y m}
    (h : Flammable s X Y H P x y m) :
    Flammable t X Y H P x y m := by
  intro q v
  obtain ⟨f,g,u⟩ := h q (p.valid v)
  rw [p.ultra, p.unit] at g
  exact ⟨f, g, (p.slots _).covers u⟩

lemma luminous {P : ℚ → Chromatic L R} {C d m}
    (h : Luminous s X Y H J P C d m) : Luminous t X Y H J P C d m :=
  fun a ha => p.flammable <| h a ha
end Retune

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
