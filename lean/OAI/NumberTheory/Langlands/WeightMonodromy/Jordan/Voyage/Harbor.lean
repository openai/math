module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Sounding

/-!
# Constructing the fleet

Combines timetables, sail construction, strips and horizontal comparison.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open Sparse Restr Incidence Real
open scoped Ac

variable {V A G : Type} {P : PhaseData G}
variable {C : Ac.{0}} [Abel C] [Measured C]
variable [Fintype A] {s : Sky C V A P} {b b' : Board} {h : b.High} {h' : b'.High}

def Resets (s : Sky C V A P) : Prop :=
  ∀ (m : Chart P), m.Full → ∀ (δ : ℝ), 0 < δ → ∀ (I : Zone),
    I.size ≤ δ * exp m.Q.I.lo → Clears s m I δ

namespace Journey

variable {b₁ b₂ : Board} {link : Link b₁ b₂} (a : Journey s link)

def δ : ℝ := a.c₂.dial.γ / 4

theorem pos : 0 < a.δ := div_pos a.c₂.dial.gamma_pos (by norm_num)

def tiny : ℝ := a.δ * exp a.floor

theorem cost : 3 * a.δ ≤ a.c₁.dial.γ * a.rail.h := by
  refine le_trans ?_ (le_mul_of_one_le_right a.c₁.dial.gamma_pos.le a.c₁.wide)
  unfold δ; linarith only [a.order, a.c₂.dial.gamma_pos]

def strips (I) := a.rail.basket s.base.basic I

theorem shared (l l') (g) (m : link.MatchLow l l' g) :
    (len C).Spans (fun v => (a.large.low l).image v ⊓
      (a.strips s.full).collect (fun i => ((a.strip i).low l').image (g v)))
      (2 * a.c₁.dial.γ * len C (s.full.atW a.large.port.slab)) := by
  obtain ⟨U, spans, le, sends⟩ := a.low l l' g m
  intro T hT
  refine (spans T (fun v => le_trans ?_ (hT v))).trans ?_
  · refine le_inf (le v) ?_
    intro x hx
    refine (a.strips s.full).mem_collect.mpr (fun i => ?_)
    rw [strips, Rail.proj]
    exact sends i v hx
  · rw [a.large.port.len_full]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [a.order, a.c₁.dial.gamma_pos]) a.large.port.pos.le

variable [Finite G] [Nonempty G] (reset : Resets s)
include reset

theorem cross (I : Zone) (tiny : I.size ≤ a.tiny) (h h') (l : b₂.Late h) (l' : b₁.Late h')
    (g) (m : link.MatchLate h h' g) (i) :
    (len C).Spans (fun o =>
      ((a.strips I).proj i).push
        ((a.large.port.orbit I (a.c₂.wing h)).block o ⊓ (a.strips I).split.part (Set.Iic i)) ⊓
        ((a.strip i).port.orbit I (a.c₁.wing h')).block (g o))
      (a.c₁.dial.γ * len C (I.atW (a.strip i).port.slab)) := by
  obtain ⟨full, k, e⟩ := a.late h h' l l' g m
  have clears := reset _ full _ a.pos I (tiny.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (a.c₂.floor_le h)) a.pos.le))
  have small := a.cost.trans_lt (mul_lt_of_lt_one_left a.rail.pos a.c₁.dial.gamma_lt)
  let t : Sounding s := ⟨I, _, a.rail, i, a.addr, a.δ, a.pos, small, clears⟩
  intro T hT
  refine (t.through T (fun j => le_trans ?_ (hT ((a.c₂.wing h).orbit j)))).trans ?_
  · exact inf_le_inf (Mor.push_mono _ (inf_le_inf (t.big.le_orbit I (a.c₂.wing h) j) le_rfl))
      (t.strip.match_fringe I e (a.c₂.coeff h) (a.c₂.floor_le h) (a.c₁.floor_le h')
        a.pos.le tiny t.v0 (sub_add_cancel ..).le j)
  · change I.size * s.n * (3 * a.δ) ≤ _
    rw [(a.strip i).port.len_at, ← mul_assoc I.size s.n ((a.strip i).port.H),
      mul_left_comm a.c₁.dial.γ]
    exact mul_le_mul_of_nonneg_left a.cost (mul_nonneg (sub_nonneg.mpr I.le) s.base.weight.le)

def fleet (reset : Resets s) : Fleet C link where
  full := s.full
  tiny := a.tiny
  tiny_pos := mul_pos a.pos (exp_pos _)
  p := a.c₁.dial.pace
  q := a.c₂.dial.pace
  order := a.order
  time := a.c₁.dial.timetable _ a.thick _ a.sep
  X := a.large.port.slab
  big := a.large.sail _ (mul_le_mul_of_nonneg_right
    (div_le_self a.c₂.dial.gamma_pos.le (by norm_num)) (exp_pos _).le)
  mass_pos := a.large.port.len_full.symm ▸ a.large.port.pos
  Strip := Fin a.rail.N
  Y i := (a.strip i).port.slab
  small i := (a.strip i).sail _ (mul_le_mul_of_nonneg_right
    ((div_le_self a.c₂.dial.gamma_pos.le (by norm_num)).trans a.order) (exp_pos _).le)
  strips := a.strips
  natural := a.rail.natural s.base.basic
  low := a.shared
  cross := a.cross reset

theorem dd (assembly : Assembly) (ε η : ℝ)
    (he : 1000 * a.c₁.dial.γ ≤ ε) (hn : 1000 * a.c₂.dial.γ ≤ η) :
    ∃ M : ℝ, 0 < M ∧ ∀ ℓ : Length C ℝ, (∀ U, ℓ U = M⁻¹ * len C U) →
      Nonempty (DD ℓ link ε η) :=
  assembly C _ _ link (a.fleet reset) ε η he hn

end Journey
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
