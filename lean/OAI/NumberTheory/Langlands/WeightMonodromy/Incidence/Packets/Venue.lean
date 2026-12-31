module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Stage
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Zoom
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Height.HeightLoom
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Assembly
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot

/-!
# Packet venues

An arena known to host full incidence on any valid scale within a
given radius. Includes the screen for recovering prime marks. We can
choose horizontal coordinates (at least two) and arbitrary floors.

Also: assembling a height Loom from numerical conditions (Warp), given
a suitable board.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

open Real Restr

/-- The restriction venue. -/
structure Venue (K : GField) (V A : Type) (C : Ac.{0}) where
  diagram : Diagram C V A K.G
  world : World V A K.G
  active : Set V

variable {K K₀ : GField} {V A : Type} {C : Ac.{0}}
variable (v : Venue K V A C)

/-- The standing route; only the scale changes. -/
def Venue.route (p : Scale) : Route V K.G where
  toScale := p
  n := v.world.n
  logP := v.world.L
  frob := v.world.frob
  active := v.active

variable [Fintype V] [Fintype A] [Abel C] [Measured C]

def Venue.atlas (p : Scale) (x a) :=
  Incidence.atlas v.diagram v.world id (v.route p) x a (v.route p).taps (v.route p).taps

variable (reg : Finset K.G → Prop) (bad : Set (FinPlace ℚ)) (T : ℝ)

/-- A scale whose route is ready. -/
structure Live (p : Scale) : Prop where
  platform : ∃ i, Platform v.diagram v.world id (v.route p) i reg
  tiny : Meter v.diagram v.world id p.R Meter.tiny
  screen : (v.route p).Screen bad T

structure Armed (R : ℝ) : Prop where
  coords : ∃ i j : A, i ≠ j
  live {p : Scale} : p.R = R → p.Valid → Live v reg bad T p

variable {v reg bad T}

namespace Live

variable {p : Scale} (h : Live v reg bad T p)
include h

lemma works :
    Works v.diagram v.world id (v.route p) reg := by
  obtain ⟨_, s⟩ := h.platform
  exact s.works

lemma regular : (v.route p).Regular reg := h.works.toRegular

lemma valid : p.Valid := h.regular.toValid

lemma diagram : v.diagram.Valid v.world := by
  obtain ⟨_, s⟩ := h.platform
  exact s.diagram

lemma floor : ∃ a ≤ 0, v.world.degree a = p.d := by
  obtain ⟨i, s⟩ := h.platform
  refine ⟨- (v.route p).stake i, neg_nonpos.mpr (s.stake_nonneg i), ?_⟩
  rw [World.degree, World.dot_neg, neg_neg]
  exact s.dot_stake

variable {x : A → ℝ} {a : V → ℝ}

lemma size (hx : width x = p.H) (ha : v.world.degree a = p.d) :
    len C (v.diagram.box x a) = p.vol := by
  rw [h.diagram.len_box (hx.symm ▸ h.valid.H_pos.le), hx, ha,
    max_eq_left h.valid.d_pos.le]
  rfl

lemma law (hx : width x = p.H) (ha : v.world.degree a = p.d) :
    IncidenceLaw (v.route p) (len C).sb (v.atlas p x a) reg :=
  h.works.incidence hx ha h.works.taps le_rfl h.works.taps le_rfl

lemma scope (hx : width x = p.H) (ha : v.world.degree a = p.d) (ha' : a ≤ 0)
    {M : Board} (hm : M.Modest) (hr : M.R = p.R)
    {Q U : Side K.G} (q : p.Soft Q) (density : 1 / p.R ≤ Q.density)
    (u : p.High U) (hl : reg U.S) (hi : M.Marks U.I) :
    Zoom.Scope v.diagram v.world id (v.route p) x a (M.low Q) (M.high U) := by
  obtain ⟨_, s⟩ := h.platform
  have bench := Bench.mk s hx ha
  refine bench.scope h.tiny ha' q ?_ density ?_ ?_ hl
  · exact h.valid.detail (by
      rw [Scale.η, ← hr]
      exact Board.Controlled.low hm le_rfl (hr.symm ▸ q.lo) (hr.symm ▸ q.hi))
      q.toGood q.lo q.hi
  · exact s.right (hm.high hr u)
  · exact M.cut_low (by rw [hr]; exact s.mem_logs) hi

lemma square (hx : width x = p.H) (ha : v.world.degree a = p.d)
    {M : Board} (hm : M.Modest) (hr : M.R = p.R)
    {Q U : Side K.G} (q : p.Low Q)
    (u : p.High U) (hl : reg U.S) (hi : M.Marks U.I) :
    Zoom.LocalSquare v.diagram v.world id (v.route p) x a (M.low Q) (M.high U)
      (p.ε * p.vol) := by
  have c := hm.connect hr h.regular.toRanged q u hi
  exact (h.law hx ha).square c.low c.high hl c.cut

end Live

namespace Height

/-- Given geometric inputs and valid scale in range, get a Height packet. -/
theorem Warp.packet {le : K₀ ≤ K} {B s : ℝ} {p : Scale}
    {Q U : Side K₀ → Incidence.Side K.G}
    (h : Warp le B T s reg Q U p)
    (hp : p.Valid)
    (g : Armed v reg bad T p.R)
    {M : Board} (hm : M.Modest) (hr : M.R = p.R)
    (hq : ∀ a, M.Marks (Q a).I) (hu : ∀ a, M.Marks (U a).I) :
    ∃ X : C, len C X = 1 ∧ Nonempty (Packet le bad B T s X) := by
  classical
  obtain ⟨i, _, _⟩ := g.coords
  have l := g.live rfl hp
  obtain ⟨a, _, ha⟩ := l.floor
  let x : A → ℝ := Pi.single i p.H
  have hx : width x = p.H := width_single _ _
  have w : Loom le B T s reg Q U bad (v.route p) (v.atlas p x a) M :=
    ⟨h, l.regular, l.law hx ha, l.screen, hm, hr, hq, hu⟩
  exact ⟨_, (l.size hx ha).trans h.vol, w.packet⟩

end Height

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
