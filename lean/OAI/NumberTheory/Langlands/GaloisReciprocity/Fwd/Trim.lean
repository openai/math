module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Tape
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid.Rank
import OAI.NumberTheory.Langlands.PMeter.Split

/-!
# Trimming boxes

Continuity under shifting, rational approximation.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {L : ℝ}

theorem shift_zero (B : Box L) : B.shift 0 = B := by ext <;> simp

theorem shift_shift (B : Box L) (t s) : (B.shift t).shift s = B.shift (t + s) := by
  ext <;> simp [add_assoc]

theorem shift_mono (t) {X Y : Box L} (h : X ≤ Y) : X.shift t ≤ Y.shift t :=
  ⟨by simpa using h.1, h.2⟩

/-- Strictly interior subbox. -/
structure Trim (A B : Box L) : Prop where
  lo : B.band.lo < A.band.lo
  hi : A.band.hi < B.band.hi
  age : A.age < B.age

variable {A B : Box L}

namespace Trim

theorem le (h : Trim A B) : A ≤ B := ⟨⟨h.lo.le, h.hi.le⟩, h.age.le⟩

theorem mass_lt (h : Trim A B) : A.mass < B.mass :=
  (mul_lt_mul_of_pos_right h.age A.band.len_pos).trans_le
    (mul_le_mul_of_nonneg_left (len_mono h.le.1) B.pos.le)

theorem shift (h : Trim A B) (t) : Trim (A.shift t) (B.shift t) :=
  ⟨by simpa using h.lo, by simpa using h.hi, h.age⟩

theorem evShift {t} (h : Trim A (B.shift t)) :
    ∀ᶠ s in 𝓝 t, Trim A (B.shift s) := by
  have l : ContinuousAt (fun s => (B.shift s).band.lo) t :=
    continuousAt_const.add continuousAt_id
  have r : ContinuousAt (fun s => (B.shift s).band.hi) t :=
    continuousAt_const.add continuousAt_id
  filter_upwards [l.eventually (gt_mem_nhds h.lo), r.eventually (lt_mem_nhds h.hi)]
  exact fun _ l r => ⟨l,r,h.age⟩

theorem evShift_zero (h : Trim A B) : ∀ᶠ s in 𝓝 0, Trim A (B.shift s) :=
  evShift ((shift_zero B).symm ▸ h)

end Trim

private theorem right {x : ℝ} {p : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ q : ℚ, x < q ∧ p q := by
  obtain ⟨l, r, ⟨hl, hr⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr
  exact ⟨q, hq, h ⟨hl.trans hq, hq'⟩⟩

private theorem left {x : ℝ} {p : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ q : ℚ, ↑q < x ∧ p q := by
  obtain ⟨l, r, ⟨hl, hr⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hl
  exact ⟨q, hq', h ⟨hq, hq'.trans hr⟩⟩

theorem exists_trim (B : Box L) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A, Trim A B ∧ RatBox A ∧ m * (B.mass - A.mass) < ε := by
  let f l r a := m * (B.mass - a * (r - l))
  have h : f B.band.lo B.band.hi B.age < ε := by
    change m * (B.mass - B.mass) < ε
    simpa
  obtain ⟨l, ll, lh, h⟩ := right (x := B.band.lo)
    ((eventually_lt_nhds B.band.lt).and
      ((show Continuous (fun x => f x B.band.hi B.age) from by unfold f; fun_prop).continuousAt.eventually
      (gt_mem_nhds h)))
  obtain ⟨r, rh, lr, h⟩ := left (x := B.band.hi)
    ((eventually_gt_nhds lh).and
      ((show Continuous (fun x => f l x B.age) from by unfold f; fun_prop).continuousAt.eventually
      (gt_mem_nhds h)))
  obtain ⟨a, ah, ap, h⟩ := left (x := B.age)
    ((eventually_gt_nhds B.pos).and
      ((show Continuous (f l r) from by unfold f; fun_prop).continuousAt.eventually
      (gt_mem_nhds h)))
  have short := (sub_le_sub rh.le ll.le).trans B.band.short
  exact ⟨⟨⟨l,r,lr,short⟩, a, ap⟩, ⟨ll,rh,ah⟩, ⟨⟨l,rfl⟩, ⟨r,rfl⟩, ⟨a,rfl⟩⟩, h⟩

/-- Continuity for rank-controlled box maps on the shift orbit. -/
theorem continuous_shift {α : Type*} [PseudoMetricSpace α] {f : Box L → α} (m : ℝ)
    (h : ∀ t C, Trim C (B.shift t) → dist (f C) (f (B.shift t)) ≤
      m * (B.mass - C.mass)) : Continuous (fun t => f (B.shift t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C, hc, _, hlt⟩ := exists_trim (B.shift t) m (half_pos he)
  rw [mass_shift] at hlt
  filter_upwards [hc.evShift] with s hs
  calc dist _ _ ≤ dist _ (f C) + dist (f C) _ := dist_triangle ..
       _ < ε/2 + ε/2 := by
          rw [dist_comm]
          exact add_lt_add ((h _ _ hs).trans_lt hlt) ((h _ _ hc).trans_lt hlt)
       _ = ε := add_halves _

variable {R : Arith} {P : PrimePlaces R} {U : Set Nat.Primes}

namespace SlotScalar.Valid

variable {t : SlotScalar R L} (v : t.Valid P U)
include v

theorem dist_slot_of_le (h : A ≤ B) (b : B.mass ≤ t.width) :
    dist (t.slot A) (t.slot B) = t.mult * (B.mass - A.mass) := by
  rw [dist_eq_rdist, rdist_of_le (v.mono h b), v.rk_slot b,
    v.rk_slot ((mass_mono h).trans b), mul_sub]

theorem continuous_slot_shift (b : B.mass ≤ t.width) :
    Continuous (fun s => t.slot (B.shift s)) := by
  apply continuous_shift t.mult
  intro s C h
  rw [v.dist_slot_of_le h.le ((mass_shift ..).trans_le b), mass_shift]

end SlotScalar.Valid

namespace SlotTape.Valid

variable {X : Type} [MeasurableSpace X] {σ : Measure X}
variable {t : SlotTape R L X} (v : t.Valid P U σ)
include v

theorem dist_mark_of_le (h : A ≤ B) (b : B.mass < t.width) (s) :
    dist ((t.mark A).cell s) ((t.mark B).cell s) ≤ t.mult * (B.mass - A.mass) := by
  rw [← v.toValid.dist_slot_of_le h b.le, dist_eq_rdist, rdist_of_le (v.mark_mono h b s),
    ← PMeter.inf_cell_of_le (v.mark_mono h b), inf_comm, ← gap,
    dist_eq_rdist, rdist_comm, ← v.carrier b, ← v.carrier ((mass_mono h).trans_lt b)]
  exact (gap_mono_left ((t.mark B).cell_le s) _).trans (gap_le_rdist ..)

theorem continuous_mark_shift (b : B.mass < t.width) (s) :
    Continuous (fun u => (t.mark (B.shift u)).cell s) := by
  apply continuous_shift (f := fun A => (t.mark A).cell s) t.mult
  intro u C h
  simpa only [mass_shift] using v.dist_mark_of_le h.le ((mass_shift ..).trans_lt b) s

end SlotTape.Valid

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
