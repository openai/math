module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Sites
public import OAI.NumberTheory.Langlands.BraidPersistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Fare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapIdeal

/-! Places and ideals transport along a change of realization. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue

open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {D : Venue L}
  {R S : Arith} {i : Map L.H R} {j : Map L.H S}
  (a : D.Ideals i) (b : D.Ideals j)
  (m : Map R S) (e : ∀ X, Nonempty (IsoA (j.c X) (m.c (i.c X))))

private lemma neg (v : R.Place) (t) : v.path t + v.path (-t) = 0 :=
  (v.path_add t (-t)).symm.trans (by rw [add_neg_cancel, v.path_zero]; rfl)

private lemma same {v w : R.Place} (h : ∀ t, 0 ≤ t → v.path (-t) = w.path (-t)) :
    v = w := by
  have p : v.path = w.path := by
    funext t
    rcases le_total t 0 with n|n
    · simpa using h (-t) (neg_nonneg.mpr n)
    · calc
        _ = v.path t + (w.path t + w.path (-t)) := by rw [neg,add_zero]
        _ = w.path t := by rw [add_left_comm, ← h t n, neg, add_zero]
  have g := v.path_deg 1
  rw [p,w.path_deg,mul_one,mul_one] at g
  cases v; cases w; congr
  exact g.symm

include a b e

public theorem drive {P} (h : InCone (eta L) P) :
    m.ideal (D.ideal i P) = D.ideal j P := by
  refine ((b.limit h _).mp ?_).symm
  intro f g r t
  choose k tk using fun n => a.takes (f n)
  let p := Gauge.unitFare i
  let q := Gauge.unitFare j
  have s n : Gauge.Sent m.c (k n) (g n) :=
    ⟨(q.sent (t n)).rank.trans (p.sent (tk n)).rank.symm,
      ⟨(m.c.iso (p.sent (tk n)).iso.some).symm.trans
        ((e _).some.symm.trans (q.sent (t n)).iso.some)⟩⟩
  let I := D.ideal i P
  have s' : Gauge.Sent m.c (.ofIdeal I) (.ofIdeal (m.ideal I)) :=
    ⟨S.rank_unit.trans R.rank_unit.symm, m.quot_ideal I⟩
  unfold Gauge.Equivalent
  simp_rw [show D.ideal i P = I from rfl, (Gauge.unitFare m).delta (s _) s', one_mul]
  exact (a.limit h _).mpr rfl r tk

public theorem drive_visit {V v r w s}
    (iv : D.Visit i V v r) (jw : D.Visit j V w s) :
    m.place v = w := by
  refine same fun t ht => ?_
  obtain ⟨h,I⟩ := a.shift iv ht
  obtain ⟨-,J⟩ := b.shift jw ht
  rw [m.path_place, ← I, ← J, ← drive a b m e h]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
