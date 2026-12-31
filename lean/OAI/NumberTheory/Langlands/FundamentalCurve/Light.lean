module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.Profile.Pleat.Surround
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-!
# Light intensity continuous in profile

Weight the test response by (unnormalized) mass.
Then variable-depth changes are Lipschitz *uniformly* in tests, as needed
to approximate a general profile while keeping a separating response.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Blend

open ArithmeticIntersections Arith
open scoped Ac

theorem via_between {R : Arith} {a b c : R.C → ℝ} (m : Blend a b c)
    {x y z : ℝ} (ha : IsProbe a x) (hb : IsProbe b y) (hc : IsProbe c z)
    (t : PointTest R) :
    y * t.via b ≤ x * t.via a ∧ x * t.via a ≤ y * t.via b + z := by
  have l := (le_add_of_nonneg_right (hc.read.rk_nonneg t.f)).trans (m.lower t.f)
  have u := (m.upper t.f (aid _)).trans (add_le_add le_rfl (hc.read.rk_le_tgt _))
  simp at u; rw [hc.bundle] at u
  rw [t.rk_eq ha.read,t.rk_eq hb.read,ha.bundle,hb.bundle] at l u
  constructor <;> apply le_of_mul_le_mul_right _ t.pos
  · linarith only [l]
  · linarith only [u]

end OAI.NumberTheory.Langlands.FundamentalCurve.Blend

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

def light (l : t.Label G) (x : s.D.Spec) (a : Profile G) (p : PointTest s.plate.H) :=
  a.mass * p.via (s.band l x 0 a)

def Fresh (l : t.Label G) (a : Profile G) : Prop :=
  l.Regular a ∧ LowerSemicontinuous a.toFun

variable {a b : Profile G}
include h

theorem inf_fresh (fa : Fresh l a) (fb : Fresh l b) : Fresh l (a ⊓ b) :=
  ⟨Tape.Label.Regular.inf h.label h.tape fa.1 fb.1, fa.2.inf fb.2⟩

theorem fresh_near [T2Space G] [SecondCountableTopology G]
    (a : Profile G) {V} (cv : IsClosed V) (hv : tsupport a ⊆ interior V)
    (ε) (he : 0 < ε) :
    ∃ b, Fresh l b ∧ tsupport b ⊆ V ∧ dist a b < ε :=
  (h.separation.pleat h.tape h.label).dense_supported (fun _ _ fa fb => h.inf_fresh fa fb) a cv hv ε he

theorem fresh_ok (fa : Fresh l a) {w} (hw : a.mass < w) :
    l.SlotOK w a :=
  ⟨h.firm a fa.1, .inl hw⟩

theorem fresh_ok' (fa : Fresh l a) : l.SlotOK (a.mass+1) a :=
  h.fresh_ok fa (lt_add_of_pos_right _ one_pos)

theorem fresh_probe (fa : Fresh l a) (x : s.D.Spec) :
    IsProbe (s.band l x 0 a) a.mass := by
  simpa using! h.here.lamp.probe (h.here.lamp.valid.gzero (h.ok h.hasTape (h.fresh_ok' fa))) x

variable (x : s.D.Spec) (p : PointTest s.plate.H)

theorem light_add (fa : Fresh l a) :
    light l x a p * s.plate.H.rk p.tgt.obj + s.band l x 0 a p.f.range.quot =
      a.mass * s.plate.H.rk p.tgt.obj := by
  have r := h.fresh_probe fa x
  have e := p.rk_eq r.read
  rw [rkArrow,r.bundle] at e
  unfold light
  linarith only [e]

variable [IntervalAPI] [TotalKit R]

theorem light_between (fa : Fresh l a) (fb : Fresh l b) (ab : a ≤ b) :
    light l x a p ≤ light l x b p ∧ light l x b p ≤ light l x a p + (b.mass - a.mass) := by
  have hb := h.ok h.hasTape (h.fresh_ok' fb)
  have ha := h.ok h.hasTape (h.fresh_ok fa ((Profile.mass_le_mass ab).trans_lt
    (lt_add_of_pos_right _ one_pos)))
  exact (h.here.lamp.blend (h.here.lamp.valid.gzero ha) ⟨ha,hb,ab⟩ x).via_between
    (h.fresh_probe fb x) (h.fresh_probe fa x) (h.here.lamp.probe ⟨ha,hb,ab⟩ x) p

theorem light_le (fa : Fresh l a) (fb : Fresh l b) :
    light l x a p ≤ light l x b p + dist a b := by
  rw [Profile.dist_eq_mass_sup_sub_inf]
  have f := h.inf_fresh fa fb
  exact (h.light_between x p f fa inf_le_left).2.trans (add_le_add
    (h.light_between x p f fb inf_le_right).1
    (sub_le_sub (Profile.mass_le_mass le_sup_left) le_rfl))

end OAI.NumberTheory.Langlands.FundamentalCurve.Weather
