module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Ghost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationConcert
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.ProbeBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular.Information
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-!
# Testing tape overlaps with the forward probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Filter Fwd Delta
open scoped Topology
variable {L : ℝ} {t : Terrain} {f : Fixture L} {q : Probe L}
  {v : Venue f} {D : Desk t}


def dial (X : t.Frame L) := X.val.mass + 1

theorem lt_dial (X : t.Frame L) : X.val.mass < dial X := lt_add_one _
theorem dial_pos (X : t.Frame L) : 0 < dial X := X.val.mass_pos.trans (lt_dial X)

variable (b : Broadcast v D) {a : Mat}

/-- Evaluation of a low (or high) test predicate at a slot. -/
def stamp (X : t.Frame L) (w) (x : D.F.pred a) : ((b.T.array a).T w).Cut :=
  ((b.T.array a).evG X w).push (b.showAt.glyph x X w)

variable (qv : Swift t q)

/-- Raw overlap in the whole tape, specialized over sampled windows. -/
def meter (X : t.Frame L) (w) (x y : D.F.pred a) (i : Probe.Index) :=
  q.overlap v.B.P t.good ((b.T.array a).T w) X i
    (stamp b (qv.frame i) w y) (stamp b X w x)

/-- Pair recording the meter and the horizon. This takes care of all notes at once. -/
def Session (X : t.Frame L) :=
  ∃ p : D.Pair, p.Horizon q.innerU (-X.val.band.hi) (-X.val.band.lo) ∧
    ∀ x y, Tendsto (meter b qv X (dial X) x y) q.flt (𝓝 (p.hit x y * X.val.mass))

lemma tone (x : D.F.pred a) : Tone _ _ (b.showAt.glyph x) (rk x) := by
  have h := b.laws.warm
  rw [Tone, ← b.unit]
  exact ⟨h.pure x,h.cheap x,fun _ _ => by rw [b.laws.rank, b.unit, one_mul]⟩

variable {w : ℝ}

lemma stamp_le (X : t.Frame L) (x : D.F.pred a) :
    stamp b X w x ≤ ((b.T.array a).slotScalar w).slot X := by
  rw [ETape.slotScalar_slot, ← Mor.push_top]
  exact Mor.push_mono _ le_top

lemma stamp_top (X : t.Frame L) :
    stamp b X w (⊤ : D.F.pred a) = ((b.T.array a).slotScalar w).slot X := by
  have k : b.showAt.glyph (⊤ : D.F.pred a) X w = ⊤ := (b.showAt.generic X w).app_top
  rw [stamp, k, Mor.push_top]; rfl

variable (h : (b.T.array a).Valid)
include h

lemma stamp_rank {X : t.Frame L} (hw : X.val.mass < w) (x : D.F.pred a) :
    rk (stamp b X w x) = rk x * X.val.mass :=
  ((len _).sb_push_monic (h.evG_monic hw) _).trans ((tone b x).2.2 X w)

def query (x : D.F.pred a) (w : ℝ) (i : Probe.Index) :=
  stamp b (qv.frame i) w x

lemma stamp_projects (p : Nat.Primes) (X : t.Frame L) {u} (hu : 0 < u)
    (le : u ≤ w) (x : D.F.pred a) :
    ((b.T.array a).radTG p u w).push (stamp b X w x) = stamp b X u x := by
  unfold stamp
  rw [← Mor.seq_push, h.ev_radTG _ _ hu.le le, Mor.seq_push,
    (tone b x).1.stable p trivial trivial le]

lemma density (hw : 0 < w) (x : D.F.pred a) :
    q.density (query b qv x w) = rk x := by
  unfold Probe.density
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [qv.mass.eventually (gt_mem_nhds hw)] with i hi
  simp only [query, stamp_rank b h (X := qv.frame i) hi x]
  exact (mul_div_cancel_right₀ _ (q.high i).mass_pos.ne').symm

variable [ConcertAPI]

lemma efficient (hw : 0 < w) (x : D.F.pred a) :
    ((b.T.array a).slotScalar w).Efficient q (query b qv x w) := by
  constructor
  · exact Eventually.of_forall fun i => stamp_le b (qv.frame i) x
  rw [density b qv h hw]
  intro ε hε
  have r := (ConcertAPI.tariff h qv.room hw).efficient qv (tone b x) ε hε
  exact Probe.eventually (r.mono fun _ hk => Eventually.of_forall fun n =>
    let ⟨y,_,d,c⟩ := hk n
    ⟨y,(dist_comm ..).le.trans d,c⟩)

variable [ETape.SlotValidAPI]
variable (theory : q.Theory v.B.P t.good)
include qv theory

lemma laws (hw : 0 < w) :
    ((b.T.array a).slotScalar w).ProbeLaws q v.B.P t.good := by
  let T := (b.T.array a).slotScalar w
  have hv := ETape.SlotValidAPI.valid h hw t.good
  refine theory.laws hv ?_
  have e : query b qv (⊤ : D.F.pred a) w = T.highSlot q := funext fun i => stamp_top b _
  have g := (efficient b qv h hw (⊤ : D.F.pred a)).affordable
  rw [e] at g
  have r : q.density (T.highSlot q) = T.mult := by
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [qv.mass.eventually (gt_mem_nhds hw)] with i hi
    have k : rk (T.highSlot q i) = T.mult * (q.high i).mass :=
      hv.slot_rank (le_of_lt hi)
    rw [k,mul_div_cancel_right₀ _ (q.high i).mass_pos.ne']
  rw [r] at g
  exact g

def tax (y : D.F.pred a) (w : ℝ) : ((b.T.array a).T w).Cut → ℝ :=
  (q.schedule _).delta (query b qv y w)

lemma gain (hw : 0 < w) (y : D.F.pred a) :
    Gain (tax b qv y w) :=
  (laws b qv h theory hw).reg.delta_gain _

lemma tax_le (hw : 0 < w) (y : D.F.pred a) (z) : tax b qv y w z ≤ rk z :=
  (laws b qv h theory hw).reg.delta_le_rk _ _

lemma tax_slot {X : Box L} (hx : X.mass < w) (y : D.F.pred a) :
    tax b qv y w (((b.T.array a).slotScalar w).slot X) = X.mass * rk y := by
  have hw := X.mass_pos.trans hx
  have k := (laws b qv h theory hw).slot (efficient b qv h hw y) hx
  rwa [density b qv h hw] at k

lemma payment {X : t.Frame L} (hx : X.val.mass < w) (x y : D.F.pred a) :
    ∃ r, Tendsto (meter b qv X w x y) q.flt (𝓝 r) ∧
      r ≤ tax b qv y w (stamp b X w x) := by
  have hw := X.val.mass_pos.trans hx
  exact (laws b qv h theory hw).payment (efficient b qv h hw y).test hx (stamp_le b X x)

/-- Native charge upper bound, also for arrays (nonvoid case). -/
lemma meter_le {X : t.Frame L} (hx : X.val.mass < w) (x y : D.F.pred a) :
    ∃ r, Tendsto (meter b qv X w x y) q.flt (𝓝 r) ∧ r ≤ rk x * X.val.mass := by
  obtain ⟨r,c,p⟩ := payment b qv h theory hx x y
  rw [← stamp_rank b h hx]
  exact ⟨r,c,p.trans (tax_le b qv h theory (X.val.mass_pos.trans hx) y _)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
