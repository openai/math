module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Parade
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.GlowInterval

/-! Intervals for the moving runners. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Parade
open PIT Rees Pane

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

variable {P : Parade E A d} {h : ℚ} {a : A}

structure Slit (a : A) (b x : ℝ) (s : P.lane) : Prop where
  high (v) : s.hi v = (P.pi v).slitCut a b x
  low (v) : s.lo v = (P.pi v).slitCut a b (x + d.W)

abbrev Leaf (a : A) (b : ℝ) := Slit (P := P) a b 0

structure Bar (a : A) (g : Grid) (i : ℕ) (s : P.lane) : Prop where
  high (v) : s.hi v = (P.pi v).bar a g i 0
  low (v) : s.lo v = (P.pi v).bar a g i d.W

omit [GeneralizedBooleanAlgebra A] in
lemma Bar.start {g i} {s : P.lane} (z : Bar a g i s) (hi : i = 0) :
    Leaf a g.j s where
  high v := by rw [z.high, hi, Prism.bar_zero]
  low v := by rw [z.low, hi, Prism.bar_zero, zero_add]

namespace Marches

variable [(wheel U p).U.CI]
variable (m : P.Marches μ Ω h)
include m

lemma slit (le : a ≤ Ω) (j : Steps h) {x : ℝ} (hx : 0 ≤ x) :
    ∃ s : P.lane, Slit a j x s := by
  have b : 0 ≤ ((j : ℚ) : ℝ) := Rat.cast_nonneg.mpr j.2.1.le
  obtain ⟨s,t,u⟩ := Display.mk_of (X := P.film) (light_sat U (bulbs p)).full
    (fun v => (P.pi v).slitCut a j x)
    (fun v => (P.pi v).slitCut a j (x+d.W))
    (fun v => by
      have r := m.line v a
      refine glow_interval r.flat _ _ (r.slit_anti b hx (le_add_of_nonneg_right (m.wp v))) ?_
      rw [Mor.push_le_iff]
      exact (r.slit_clip b hx (m.wp v)).ge.trans inf_le_right)
    (fun e => (m.lease e m.top).slit le j.2 hx)
    (fun {v} {_} e => (m.lease e m.top).slit le j.2 (add_nonneg hx (m.wp v)))
  exact ⟨s, fun v => congrFun t v, fun v => congrFun u v⟩

lemma bar (le : a ≤ Ω) (j : Steps h) {g : Grid} (fit : FitsGrid j g)
    {i} (hi : i ≤ g.n) :
    ∃ s : P.lane, Bar a g i s := by
  obtain ⟨s,t,u⟩ := Display.mk_of (X := P.film) (light_sat U (bulbs p)).full
    (fun v => (P.pi v).bar a g i 0)
    (fun v => (P.pi v).bar a g i d.W)
    (fun v => by
      have r := m.line v a
      refine glow_interval r.flat _ _ (r.bar_anti hi le_rfl (m.wp v)) ?_
      have q := r.bar_clip hi le_rfl (m.wp v)
      rw [zero_add] at q
      rw [Mor.push_le_iff]
      exact q.ge.trans inf_le_right)
    (fun e => (m.lease e j).bar j.2.1 fit le hi le_rfl)
    (fun {v} {_} e => (m.lease e j).bar j.2.1 fit le hi (m.wp v))
  exact ⟨s, fun v => congrFun t v, fun v => congrFun u v⟩

lemma slit_iso {b x : ℝ} {l s : P.lane} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hl : Leaf a b l) (hs : Slit a b x s) :
    Nonempty (s.ratio.Iso l.ratio) := by
  have sat := light_sat U (bulbs p)
  obtain ⟨f,_⟩ := Display.exists_iso (x := l) (y := s) (u := P.slip x) sat.full sat.faithful
    (fun v => by
      have r := m.line v a
      rw [hl.high, hs.low, hs.high, r.slit_zero hb, sup_comm]
      exact r.slit_fill hb hx (le_add_of_nonneg_right (m.wp v)))
    (fun v => by
      have r := m.line v a
      rw [hl.high, hl.low, hs.low, r.slit_zero hb, zero_add, add_comm x, inf_comm]
      exact r.slit_clip hb (m.wp v) hx)
  exact ⟨backIso f⟩

lemma step (le : a ≤ Ω) {g : Grid} {i} (hi : i < g.n)
    (k : Steps h) (hk : g.k i = (k : ℚ))
    {x y l : P.lane} (ax : Bar a g i x) (ay : Bar a g (i+1) y)
    (al : Leaf a k l) :
    Glint x.ratio y.ratio l.ratio l.ratio := by
  obtain ⟨r,tr⟩ := m.slit le k (g.s_nonneg i)
  obtain ⟨s,ts⟩ := m.slit le k (g.s_nonneg (i+1))
  have w := g.s_mono (Nat.le_succ i)
  have sat := light_sat U (bulbs p)
  have start := Display.glint (x := y) (r := x) (s := s) (t := r) sat.full sat.faithful
    (fun v => by rw [ay.high, ax.high, ts.high, Prism.bar_succ, zero_add, hk])
    (fun v => by rw [ay.low, ax.low, ts.low, Prism.bar_succ, add_comm d.W, hk])
    (fun v => by
      rw [ax.high, tr.high, ts.high, ← hk, (m.line v a).cover hi.le le_rfl (by simpa using w),
          zero_add])
    (fun v => by
      rw [ax.low, tr.low, ts.low, ← hk, add_comm _ d.W, add_comm (g.s (i+1)),
        (m.line v a).cover hi.le (m.wp v) (by gcongr)])
  have b : 0 ≤ ((k : ℚ) : ℝ) := Rat.cast_nonneg.mpr k.2.1.le
  exact start.replace (m.slit_iso b (g.s_nonneg _) al ts).some
    (m.slit_iso b (g.s_nonneg _) al tr).some

end Marches
end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
