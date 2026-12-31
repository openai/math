module

import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Beam
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Moving a grade to a thinner slot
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

structure Mirror (l : t.Label G) (i : Box L) (a b a' b' : Profile G) : Prop where
  slots : l.HasSlots
  big (w) : l.slots.GOK w a b
  small (w) : l.slots.GOK w a' b'
  box : b ≤ i.profile
  max : a ⊔ b' = b
  min : a ⊓ b' = a'

namespace Mirror

variable (r : Mirror l i a b a' b')
include r


theorem left : a' ≤ a := r.min.ge.trans inf_le_left
theorem right : b' ≤ b := le_sup_right.trans r.max.le

theorem moment : b.moment - a.moment = b'.moment - a'.moment := by
  rw [← r.max, ← r.min]
  linarith only [Profile.moment_sup_add_moment_inf a b']

variable (w x y : ℝ) [LengthComplete R.G]
variable (h : l.ValidAt p σ)
include h

local notation:max "F" => Place.reduce (P.place p) x y

private theorem meet :
    ((F).map ((S).res w b a)).ker ⊓ ((F).map ((S).res w b b')).ker = ⊥ := by
  have d := r.slots.valid
  have epi {c} (o : l.SlotOK w c) (fit : c ≤ i.profile) :
      ((F).map (l.boxMap i w c)).Epic :=
    ((ϖ).reduce_rightExact x y).map_epic (d.boxMap_epic i o fit)
  have e {c} (o : l.SlotOK w c) (fit : c ≤ i.profile) :
      ((F).map (l.boxMap i w c)).ker = l.spSlotK p i w x y c := by
    have u := h.tape.places.sp_pull h.mem (A := t.S i w) (B := (S).slot w c) _ (epi o fit) ⊥
    rw [Mor.pull_bot, h.tape.places.sp_bot h.mem, Mor.pull_bot, ← Bundle.fiber_ker,
      d.boxMap_ker i o fit, (o.regular i w).fiber_sat] at u
    exact u.symm

  have g := r.big w
  have k : (S).GOK w b' b := ⟨(r.small w).right, g.right, r.right⟩
  apply (epi g.right r.box).pull_injective
  rw [Mor.pull_inf, Mor.pull_bot, ← Mor.ker_seq, ← Mor.ker_seq, ← AF.map_seq,
    ← AF.map_seq, d.boxMap_res i g r.box, d.boxMap_res i k r.box,
    e g.left (g.le.trans r.box), e k.left (k.le.trans r.box), e g.right r.box,
    ← (h.slot_laws i w x y).sup, r.max]

private theorem mono :
    ((F).map ((S).gres w a b a' b')).Monic := by
  have g := r.big w
  have d := r.slots.valid
  have k := (ϖ).short_reduce x y (d.inc_short g)
  apply Mor.Monic.of_seq (g := (F).map ((S).inc w a' b'))
  rw [← AF.map_seq, d.gres_inc g (r.small w) r.left r.right, AF.map_seq, Mor.monic_iff_ker,
    Mor.ker_seq]
  apply k.monic.push_injective
  rw [Mor.push_pull, k.exact.range, Mor.push_bot, inf_comm]
  exact r.meet w x y h

theorem red_iso : ((F).map ((S).gres w a b a' b')).IsIso := by
  apply R.isIso_of_deg (r.mono w x y h)
  · simp
  · have e : b.mass - a.mass = b'.mass - a'.mass := by
      rw [← r.max, ← r.min]
      linarith only [Profile.mass_sup_add_mass_inf a b']
    have d := r.slots.valid
    rw [Place.deg_reduce, Place.deg_reduce, d.rk_grade (r.big w), d.rk_grade (r.small w), e]

end Mirror

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
