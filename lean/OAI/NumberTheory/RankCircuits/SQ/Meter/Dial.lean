module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Telescope
public import OAI.NumberTheory.RankCircuits.Tally.Val

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Meter.Rail

open Growth NSA Tally HX HX.Obj
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale}

variable {A ε η : ℝˢ} (s : Rail G A ε)

/-- Inside radius, left-open. -/
@[trop_unfold] def In (A x : ℝˢ) := -A < x ∧ x ≤ A

instance : Nonempty s.grid.cell :=
  ⟨s.grid.cellAt A ((s.inside _).mpr (by xtrop only [s.wide]))⟩

/-- Cell slot in the interior, arbitrary outside. -/
def slot (x) :=
  if h : s.grid.Inside x then s.grid.cellAt x h else Classical.ofNonempty

@[legal] theorem legal_slot : Legal s.slot := by unfold slot; legal

/-- Right endpoint. -/
def snap (x) := s.grid.right (s.slot x)

@[legal] theorem legal_snap : Legal s.snap := by unfold snap; legal

variable {x : ℝˢ}

theorem slot_eq {i} (h : s.grid.Has i x) : s.slot x = i := by
  rw [slot,dite_eq_left h.inside,h.cellAt]

theorem has (h : In A x) : s.grid.Has (s.slot x) x := by
  rw [slot,dite_eq_left ((s.inside _).mpr h)]
  exact Grain.has_cellAt _

theorem in_of_has {i} (h : s.grid.Has i x) : In A x :=
  (s.inside _).mp h.inside

theorem right_in (i) : In A (s.grid.right i) := s.in_of_has (s.grid.has_right i)

theorem snap_in (x) : In A (s.snap x) := s.right_in _

theorem snap_bounds (h : In A x) : x ≤ s.snap x ∧ s.snap x < x + ε := by
  have p := s.has h
  rw [Grain.Has,s.left] at p
  unfold snap; xtrop only [p]

/-- Finer snapping stays within the coarser cell. -/
theorem snap_has (t : Rail G A η) (finer : Mark ε η) {i} (h : t.grid.Has i x) :
    t.grid.Has i (s.snap x) := by
  have m := s.has (t.in_of_has h)
  exact ⟨h.1.trans_le m.2,(s.compare_mark m
    (finer.trans ((t.mem _).mp (t.grid.right_mem i)).1)).mp h.2⟩

/-! ## Line -/

include s in
theorem mod : G.Mod A := s.hi ▸ s.grid.hi_mod

abbrev measure := G.line (-A) A s.mod.neg s.mod

/-- Integral on the radius. -/
abbrev area := reval (G := G) s.measure

@[legal] theorem legal_area : Legal s.area := by legal

theorem in_supp {t} (h : t ∈ HMeasure.supp s.measure) : In A t := Scale.line_supp h

theorem area_const (x) : s.area (fun _ => x) = (2*G.res A) * x := by
  unfold area measure
  rw [Scale.reval_line_const]
  xrtrop only [s.wide,s.mod]

theorem line_mod (g : Scale) (ma : g.Mod A) :
    g.ModMass s.measure where
  bound := by unfold measure; xtrop only [ma]

theorem cells (f : ℝˢ → G.R) (b : s.grid.cell → G.R)
    (e : ∀ i t, s.grid.Has i t → f t = b i) (l : Legal f := by legal) :
    s.area f = Scale.sum (fun i => G.res ε * b i) := by
  have h := s.grid.lineInt_step f b e
  simp only [s.mass,s.lo,s.hi] at h
  exact h

theorem slot_area (f : s.grid.cell → G.R) (l : Legal f := by legal) :
    s.area (fun x => f (s.slot x)) = G.res ε * Scale.sum f := by
  rw [s.cells _ f (fun _ _ h => by rw [s.slot_eq h])]
  focus_sum; exact fun _ => rfl

theorem area_le (w : ℝˢ → G.R) (b : G.R)
    (h : ∀ x, In A x → w x ≤ b) (l : Legal w := by legal) :
    s.area w ≤ (2*G.res A) * b := by
  rw [← s.area_const]
  focus_sum +ae
  exact fun x m => h x (s.in_supp m)

/-- If area bounded above and deficits bounded per cell,
then each cell cost is moderate at scale g, provided cell widths are
units there. -/
theorem slot_afford {g : Scale}
    (ma : g.Mod A) (me : g.Mod ε⁻¹)
    (f : s.grid.cell → G.R) {b : G.R}
    (h : s.area (fun x => f (s.slot x)) ≤ₐ[g.v] b) (mb : g.Mod b)
    (lower : ∀ i, g.Mod (min 0 (f i)).val) (i : s.grid.cell)
    (l : Legal f := by legal) :
    g.Mod (f i) := by
  let u i := f i - min 0 (f i)
  have nu j : 0 ≤ u j := sub_nonneg.mpr (min_le_right ..)
  have m := s.line_mod g ma
  let q := s.area (fun x => min 0 (f (s.slot x)))
  have mq : g.Mod q := by unfold q; vfocus_sum; exact fun _ => lower _
  have cost : G.res ε * u i ≤ s.area (fun x => f (s.slot x)) - q := by
    have e : 0 ≤ G.res ε := by
      rw [← s.mass i]; exact Grain.mass_nonneg ..
    refine (mul_le_mul_of_nonneg_left (Scale.single_le_sum (by legal) nu i) e).trans ?_
    rw [← s.slot_area u]; unfold q u; focus_sum; exact fun _ => le_rfl
  have mod : G.Mod ε := s.width i ▸ (s.grid.right_mod i).sub (s.grid.left_mod i)
  unfold u at cost
  xrtrop only [cost,h,lower i,me,s.pos,mq,mb,mod]

theorem small_index {g : Scale} (ma : g.Mod A) (me : g.Mod ε⁻¹) : g.Small s.grid.index :=
  ⟨G.small_hFinite _, show g.Mod s.grid.card by xrtrop +cash only [ma,me,s.card]⟩

theorem small_cell {g : Scale} (ma : g.Mod A) (me : g.Mod ε⁻¹) : g.Small s.grid.cell := by
  have := s.small_index ma me
  unfold Grain.cell
  infer_instance

theorem length :
    G.res (hcard s.grid.cell) * G.res ε = 2 * G.res A := by
  have h := s.slot_area (fun _ => 1)
  rw [area_const,mul_one] at h
  simp at h
  rw [h,mul_comm]

theorem difference (f : ℝˢ → G.R) (l : Legal f := by legal) :
    s.area (fun x => f (s.snap x) - f (s.snap x - ε)) =
      G.res ε * (f A - f (-A)) := by
  change s.area (fun x => f (s.grid.right (s.slot x)) - f (s.grid.right (s.slot x) - ε)) = _
  simp only [← s.left]
  rw [s.slot_area (fun i => f (s.grid.right i) - f (s.grid.left i)),
      telescope s.grid f,s.hi,s.lo]

/-- How much snapped time to the left of an aligned mark. -/
theorem area_left {w} (m : w ∈ s.grid) :
    s.area (fun x => if s.snap x ≤ w then 1 else 0) = G.res A + G.res w := by
  obtain ⟨mw,l,u⟩ := (s.mem _).mp m
  have e := Scale.reval_line_restrict s.mod.neg (s.grid.mod m) s.mod.neg s.mod
    le_rfl u (f := fun _ => 1) (by legal)
  rw [Scale.reval_line_const,
    show max (G.res w-G.res (-A)) 0 * 1 = G.res A + G.res w by
      xrtrop only [l,s.grid.mod m,s.mod]] at e
  rw [e]
  focus_sum +ae
  intro x hx
  have h := s.in_supp hx
  have eq : x ≤ w ↔ s.snap x ≤ w := s.compare_mark (s.has h) mw
  simp [h.1,eq]

end OAI.NumberTheory.RankCircuits.SQ.Meter.Rail
