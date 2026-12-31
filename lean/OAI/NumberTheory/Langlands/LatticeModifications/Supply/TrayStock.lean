module

import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Tray series and decking facts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

namespace Tray

def Last (t : Tray) (x : Ticket) : Prop :=
  x ∈ t ∧ ∀ y ∈ t, y ≤ x

def last (t : Tray) : Ticket :=
  Classical.epsilon fun x =>
    t.Last x ∧ ∀ y, t.Last y → x.name ≤ y.name

def mark (t : Tray) (F : Face) : Marker :=
  t.last.lane.last F

end Tray

variable {I : Type} {U : UFrame I} {d e : Deck U} {F G : Face}

lemma Deck.Valid.last_ticket (v : d.Valid) (n : d.Nonempty) :
    ∀ᶠ i in U.f, (d.tray i).last = d.last.ticket i := by
  filter_upwards [v.focus] with i h
  obtain ⟨ha,k⟩ := v.last_spec n
  have lift {x} (hx : (d.tray i).Last x) : ∃ a, d.Last a ∧ a.ticket i = x := by
    obtain ⟨a,q,rfl⟩ := Finset.mem_image.mp hx.1
    exact ⟨a,⟨q,fun _ j => (h.cmp j q).mpr (hx.2 _ (Finset.mem_image_of_mem _ j))⟩,rfl⟩
  have tops : (d.tray i).Last (d.last.ticket i) := by
    refine ⟨Finset.mem_image_of_mem _ ha.1, fun y f => ?_⟩
    obtain ⟨a,t,rfl⟩ := Finset.mem_image.mp f
    exact (h.cmp t ha.1).mp (ha.2 _ t)
  have e : (d.tray i).Last (d.tray i).last ∧
      ∀ y, (d.tray i).Last y → (d.tray i).last.name ≤ y.name := by
    refine Classical.epsilon_spec (p := fun x => (d.tray i).Last x ∧
      ∀ y, (d.tray i).Last y → x.name ≤ y.name) ?_
    refine ⟨_,tops,fun _ hx => ?_⟩
    obtain ⟨_,ha,rfl⟩ := lift hx
    exact k _ ha
  obtain ⟨a,t,m⟩ := lift e.1
  have l : a.name ≤ d.last.name := show (a.ticket i).name ≤ _ from
    m ▸ e.2 _ tops
  have u := v.names t.1 ha.1 (l.antisymm (k _ t))
  rw [← m,u]

abbrev Roster (I : Type) := I → Tray

namespace Roster

def kit (x : Roster I) : I → Kit := fun i => (x i).kit

def lane (x : Roster I) : I → Lane := fun i => (x i).last.lane

def mark (x : Roster I) (F : Face) : I → Marker := fun i => (x i).mark F

structure Decks (x : Roster I) (d : Deck U) (F : Face) : Prop where
  valid : d.Valid
  nonempty : d.Nonempty
  covers : d.Covers F
  tray : x =ᶠ[U.f] d.tray

namespace Decks

variable {x y : Roster I}

theorem subface (h : x.Decks d F) (s : G ⊆ F) : x.Decks d G :=
  ⟨h.valid,h.nonempty,fun _ m => s.trans (h.covers _ m),h.tray⟩

variable (h : x.Decks d F)
include h

theorem kit : x.kit =ᶠ[U.f] d.kit :=
  h.tray.fun_comp Tray.kit

theorem lane : x.lane =ᶠ[U.f] d.last.lane :=
  (h.tray.fun_comp (fun t => t.last.lane)).trans
    ((h.valid.last_ticket h.nonempty).mono (fun _ => congrArg Ticket.lane))

theorem heading : Heading U x.kit F x.lane := by
  have s := h.valid.heading h.covers h.nonempty
  refine ⟨s.1.congr' (h.lane.symm.fun_comp Lane.n),?_⟩
  filter_upwards [s.2,h.kit,h.lane] with _ t e f
  rwa [e,f]

theorem growing : Growing U x.lane := h.heading.1

theorem leading : Leading U x.kit F x.lane :=
  ⟨h.growing,h.heading.2.mono fun _ k => k.toLeads⟩

theorem wellStocked : WellStocked U x.kit F := by
  refine ⟨?_,?_,⟨_,h.heading⟩,⟨d.first.lane,?_⟩⟩
  · intro k
    filter_upwards [h.valid.inflating k,h.kit] with _ r m
    rwa [m]
  · exact h.kit.mono fun i e => e ▸ d.lowMarks i
  · have s := h.valid.opening h.covers h.nonempty
    refine ⟨s.1,?_⟩
    filter_upwards [s.2,h.kit] with _ t e
    rwa [e]

theorem finalMarker : FinalMarker U x.kit F (x.mark F) :=
  h.leading.finalMarker

theorem gate : ∀ᶠ i in U.f, 2 ≤ (x.mark F i).addr.batch :=
  h.growing.eventually (eventually_ge_atTop 2)

theorem kit_le (k : y.Decks e G) (s : d ⊆ e) :
    ∀ᶠ i in U.f, x.kit i ≤ y.kit i := by
  filter_upwards [h.kit,k.kit] with _ f g
  rw [f,g]; exact Deck.kit_mono k.valid s _

theorem leading_sub (k : y.Decks e G) (s : d ⊆ e)
    (cofinal : ∃ a ∈ d, ∀ c ∈ e, c.tempo ≤ a.tempo) :
    Leading U y.kit G x.lane := by
  obtain ⟨a,ha,co⟩ := cofinal
  have g := k.valid.leading k.covers (s (h.valid.last_mem h.nonempty))
    ((co _ (k.valid.last_mem k.nonempty)).trans (h.valid.le_last ha).1)
  refine ⟨h.growing,?_⟩
  filter_upwards [h.lane,k.kit,g.2] with _ f j m
  rwa [f,j]

end Decks
end Roster

namespace Scale

/-- A rational amount of external battery with which to accompany a
marker to make its total scale almost one. -/
def payment (s : Scale) (m : Marker) : ℚ :=
  Classical.epsilon fun r => (0 : ℚ) < r ∧
    1 < (r:ℝ) * s.unit m ∧
    (r:ℝ) * s.unit m < 1 + 1 / ((m.addr.n:ℝ) + 1)

theorem payment_spec (s : Scale) (m : Marker) :
    0 < s.payment m ∧
    1 < (s.payment m:ℝ) * s.unit m ∧
    (s.payment m:ℝ) * s.unit m < 1 + 1 / ((m.addr.n:ℝ) + 1) := by
  have a := s.unit_pos m
  have h : 1 < 1 + 1 / ((m.addr.n:ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨q,g,k⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right a).mpr h)
  have p : 0 < (q:ℝ) := lt_trans (by positivity) g
  exact Classical.epsilon_spec
    (p := fun r => (0 : ℚ) < r ∧ 1 < (r:ℝ) * s.unit m ∧
      (r:ℝ) * s.unit m < 1 + 1 / ((m.addr.n:ℝ) + 1))
    ⟨q,by exact_mod_cast p,(div_lt_iff₀ a).mp g,(lt_div_iff₀ a).mp k⟩

theorem payment_pos (s : Scale) (m : Marker) : 0 < s.payment m :=
  (s.payment_spec m).1

theorem payment_of_unit {s t : Scale} {m : Marker}
    (h : s.unit m = t.unit m) : s.payment m = t.payment m := by
  unfold payment; rw [h]

open Topology

/-- No synchrony of scales needed. -/
theorem tendsto_payment {u : Filter I} {m : I → Marker}
    (h : Tendsto (fun i => (m i).addr.n) u atTop) (s : I → Scale) :
    Tendsto (fun i => ((s i).payment (m i):ℝ) * (s i).unit (m i)) u (𝓝 1) := by
  have n : Tendsto (fun i => 1 + 1 / (((m i).addr.n:ℝ)+1)) u (𝓝 1) := by
    simpa only [add_zero,Function.comp_apply] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h).const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds n
    (fun i => ((s i).payment_spec (m i)).2.1.le)
    (fun i => ((s i).payment_spec (m i)).2.2.le)

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Roster.Decks.unit_normal {x : Roster I}
    (h : x.Decks d F) (s : I → Scale) :
    Tendsto (fun i => ((s i).payment (x.mark F i):ℝ) * (s i).unit (x.mark F i)) U.f (𝓝 1) :=
  tendsto_payment (m := x.mark F) h.growing _

end Scale

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
