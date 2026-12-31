module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Crest
import OAI.NumberTheory.Langlands.WinBasic

/-!
# Wake and late matching

The `wake` is an age prefix indexed by absolute width; `fringe` is one piece of it.
Such fringes push to corresponding fringes under horizontal shrink.
When depth is tiny, they go to the corresponding orbit under a phase shift to
a matched wing (taking a little slack). Vertical late matching follows.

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

namespace Sky

variable (s : Sky C V A P)

abbrev shrink (I : Zone) (x y) := (s.loc.shrink x y).seg I.lo I.hi

theorem shrink_seq (I) {x y z} (h : y ≤ x) (g : z ≤ y) (hz : 0 ≤ width z) :
    s.shrink I x y ≫ₐ s.shrink I y z = s.shrink I x z := by
  unfold shrink
  rw [← Mor.seg_seq, s.base.basic.shrink_trans h g hz]

end Sky

namespace Port

variable (p p' : Port s) (m : Chart P) (I : Zone)

def fringe (u : ℝ) (j : m.Piece) : Sb (I.atW p.slab) :=
  ((s.loc.emit p.hub (m.Q.highOrd u) (m.Q.pieceBand P j) p.x).seg I.lo I.hi).range

def wake (u : ℝ) : Sb (I.atW p.slab) :=
  Finset.univ.sup (p.fringe m I u)

theorem le_wake (u j) : p.fringe m I u j ≤ p.wake m I u :=
  Finset.le_sup (Finset.mem_univ j)

private theorem high_eq (u : ℝ) :
    u / p.H * m.Q.highOrd p.H = m.Q.highOrd u := by
  rw [Side.highOrd, Side.highOrd, ← mul_div_assoc, div_mul_cancel₀ _ p.pos.ne']

private theorem wake_eq (u) : p.wake m I u = p.age m I (u / p.H) := by
  unfold wake age PlaceDiagram.age PlaceDiagram.pieceAge
  rw [p.high_eq]
  rfl

variable {u : ℝ}

private theorem div_mem (hu : u ∈ Set.Icc 0 p.H) : u / p.H ∈ Set.Icc 0 1 :=
  ⟨div_nonneg hu.1 p.pos.le, (div_le_one p.pos).mpr hu.2⟩

theorem len_wake (hu : u ∈ Set.Icc 0 p.H) :
    (len C).sb (p.wake m I u) = I.size * s.n * u := by
  rw [wake_eq, p.len_age m I (p.div_mem hu), p.len_at, ← mul_assoc I.size,
    mul_left_comm, div_mul_cancel₀ _ p.pos.ne']

theorem wake_block (hu : u ∈ Set.Icc 0 p.H) (j) :
    p.wake m I u ⊓ (p.split m I).block j = p.fringe m I u j := by
  rw [wake_eq, show (p.split m I).block j = _ from (p.packs m I).pieceSplit j, age,
    (p.packs m I).age_inf (p.div_mem hu), PlaceDiagram.pieceAge, p.high_eq]
  rfl

theorem fringe_block (hu : u ∈ Set.Icc 0 p.H) (j) :
    p.fringe m I u j ≤ (p.split m I).block j := by
  rw [← p.wake_block m I hu]
  exact inf_le_right

theorem fringe_orbit (w : Wing P b h) (hu : u ∈ Set.Icc 0 p.H) (j) :
    p.fringe w.chart I u j ≤ (p.orbit I w).block (w.orbit j) :=
  (p.fringe_block _ I hu _).trans (p.le_orbit I w j)

variable [Finite G] [Nonempty G]

theorem shrink_fringe (hu : 0 < u) (le : p'.x ≤ p.x) (j) :
    (s.shrink I p.x p'.x).push (p.fringe m I u j) ≤ p'.fringe m I u j := by
  have h := (m.high_pos hu).le
  have hub : p'.hub ≤ p.hub := by
    rw [p'.ok.hub, p.ok.hub, World.hub, World.hub]
    cases s.W.addr s.v
    · exact le_rfl
    · exact le _
  rw [fringe, Sky.shrink, ← Mor.range_seq, ← Mor.seg_seq,
    s.base.basic.emit_shrink le p'.width_nonneg p.ok.hub.ge h (s.piece_short m j),
    ← s.base.basic.send_emit p'.width_nonneg hub p'.ok.hub.ge h le_rfl le_rfl (s.piece_short m j),
    Mor.seg_seq]
  exact Mor.range_seq_le ..

omit [Nonempty G] in
theorem match_fringe {w : Wing P b h} {w' : Wing P b' h'} {g k}
    (e : w.Aligned w' g k) (coeff : 1 ≤ w.chart.coeff)
    {floor δ : ℝ} (f : floor ≤ w.chart.Q.I.lo) (f' : floor ≤ w'.chart.Q.I.lo)
    (pos : 0 ≤ δ) (tiny : I.size ≤ δ * exp floor)
    (hu : 0 < u) (gap : u + δ ≤ p.H) (j) :
    p.fringe w.chart I u j ≤ (p.orbit I w').block (g (w.orbit j)) := by
  obtain ⟨j', shift, tag⟩ := e.forth j
  rw [tag]
  refine le_trans ?_ (p.le_orbit I w' j')
  let diff := (w'.chart.stack j').total (w'.chart.Q.highOrd p.H) -
    (w.chart.stack j).total (w.chart.Q.highOrd u)

  have step : δ ≤ diff * (P.L / P.e) := by
    rw [show diff = _ from rfl, sub_mul, Chart.total, Chart.total, ← e.coeff, ← mul_sub]
    exact (le_mul_of_one_le_left pos coeff).trans
      (mul_le_mul_of_nonneg_left (by linarith only [gap]) (zero_le_one.trans coeff))
  have diff0 : 0 ≤ diff := nonneg_of_mul_nonneg_left (pos.trans step) s.tame_pos
  have low : floor ≤ min (w.chart.stack j).l (w'.chart.stack j').l :=
    le_min (f.trans (w.chart.sheet.partition.le _).1)
      (f'.trans (w'.chart.sheet.partition.le _).1)
  obtain ⟨a, _, commute⟩ := s.base.wild.coincide p.hub
    (w.chart.high_pos hu).le (w'.chart.high_pos p.pos).le
    (s.valid _ _) (s.valid _ _) shift (sub_nonneg.mp diff0) I.le
    (tiny.trans (mul_le_mul step (exp_le_exp.mpr low) (exp_pos _).le (pos.trans step)))
  rw [block]
  exact le_trans (congrArg Mor.range (commute p.width_nonneg p.ok.hub.ge)).ge (Mor.range_seq_le ..)

end Port

namespace Hull

variable [Finite G] [Nonempty G]
variable {H floor : ℝ} {z : Station A} {c : Course P b H floor} (u : Hull s z c)

omit [Nonempty G] in
theorem orbit_match (I : Zone) (h h') (l : b.Late h) (l' : b.Late h') (g)
    (m : b.Match h h' g) (tiny : I.size ≤ c.dial.γ * exp floor) :
    (len C).Spans (fun o => (u.port.orbit I (c.wing h)).block o ⊓
      (u.port.orbit I (c.wing h')).block (g o))
      (c.dial.γ * len C (I.atW u.port.slab)) := by

  obtain ⟨k, e⟩ := c.match_late _ _ l l' g m
  let v := u.port.H - c.dial.γ * u.port.H
  have pos : 0 < v := sub_pos.mpr (mul_lt_of_lt_one_left u.port.pos c.dial.gamma_lt)
  have hv : v ∈ Set.Icc 0 u.port.H :=
    ⟨pos.le, sub_le_self _ (mul_nonneg c.dial.gamma_pos.le u.port.pos.le)⟩
  have gap : v + c.dial.γ ≤ u.port.H := by
    have hh : c.dial.γ ≤ c.dial.γ * u.port.H :=
      le_mul_of_one_le_right c.dial.gamma_pos.le (c.wide.trans u.eqH.ge)
    exact (add_le_add_right hh v).trans_eq (sub_add_cancel ..)
  intro T hT
  have le : u.port.wake (c.wing h).chart I v ≤ T :=
    Finset.sup_le (fun j _ => (le_inf (u.port.fringe_orbit I (c.wing h) hv j)
      (u.port.match_fringe I e (c.coeff h) (c.floor_le h) (c.floor_le h') c.dial.gamma_pos.le
        tiny pos gap j)).trans (hT _))
  refine (sub_le_sub_left ((len C).sb_mono le) _).trans_eq ?_
  rw [u.port.len_wake _ I hv, u.port.len_at]
  unfold v; ring

def sail (tiny : ℝ) (bound : tiny ≤ c.dial.γ * exp floor) :
    Sail b c.dial.pace s.full tiny u.port.slab where
  rate := s.n * u.port.H
  law := u.port.law
  start := u.scene
  slot I h := u.port.slot I (c.wing h)
  slot_start h := u.port.slot_image s.full (c.wing h)
  slot_cut sub h := u.port.slot_cut sub (c.wing h)
  slot_spans := u.slot_spans
  orbit I h _ := u.port.orbit I (c.wing h)
  orbit_slot I h _ := u.port.slot_orbit I (c.wing h)
  orbit_cut sub h _ := u.port.orbit_cut sub (c.wing h)
  orbit_match I h h' l l' g m t := u.orbit_match I h h' l l' g m (t.trans bound)
  wind := u.wind
  trim := u.trim
  calm := u.calm
  same := u.same
  gust I J h := u.port.gust I (c.wing h) J.hi
  gust_le := u.gust_le
  cover := u.cover
  gust_match := u.gust_match

end Hull
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
