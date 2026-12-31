module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Plot
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Turn

/-!
# A one-column frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Pin Digit Real Fr Traj Rates
set_option autoImplicit false

universe u
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]


/-- Let everything out except the test axis. -/
def needle (s : Stage p ι) : Fr p ι :=
  (s.cell.erase s.axis).frame

variable {s : Stage p ι}

lemma deck_needle_le (hs : s.cell.Fit) : deck (needle s) ≤ deck s.cell.frame :=
  (hs.onePick s.axis).lower_le

lemma le_needle (hs : s.cell.Fit) (ha : s.axis ∈ s.cell.pick) :
    deck s.cell.lower ≤ deck (needle s) := by
  rw [← Cell.erase_lower ha]
  exact (hs.erase _).lower_le

lemma Central.needle_le {f : Fr p ι} (h : Central s f)
    (hs : s.cell.Fit) (ha : s.axis ∈ s.cell.pick) (hne : s.pivot ≠ s.axis) :
    deck f ≤ deck (needle s) :=
  h.trans <| sup_le (le_needle hs ha) <| Cell.thread_le_lower (c := s.cell.onePick s.axis)
    (by simp [Cell.onePick, hne])

lemma sheet_needle (hs : s.cell.Fit) (ha : s.axis ∈ s.cell.pick)
    (hne : s.pivot ≠ s.axis) (D : ℝ) :
    sheet s.cell (s.two 0 D) ⊔ deep p ι D = deck (needle s) ⊔ deep p ι D := by
  have wt : ∀ i ∈ (s.cell.erase s.axis).pick, s.two 0 D i ≤ 0 := by
    intro i hi
    simp [Stage.two,(Finset.mem_erase.mp hi).1]
  have h := Cell.lag_frame_le wt
  rw [lag_zero,lag_zero] at h
  have e := le_antisymm h <| sup_le Cell.paint_le_deck (hs.erase s.axis).lower_le
  rw [sheet, sup_comm (deck _), Cell.paint_erase ha, ← Cell.erase_lower ha,
      sup_assoc (lag _ _), ← e, sup_assoc]

  rw [show s.two 0 D s.axis = D by simp [Stage.two,hne.symm]]
  exact sup_eq_right.mpr (le_sup_of_le_right lag_le_deep)


open Matrix Period

variable {g b : GL ι ℚ_[p.val]}
local notation "G" => fiber p (DA p (Rel g b))

lemma needle_gap [Fr.API p] [(fiber p (DA p (Rel g b))).Laws] (h : lat b ≤ lat g)
    {D C d} {f : Fr p ι}
    (hD : 0 ≤ D)
    (hs : s.cell.Fit) (ha : s.axis ∈ s.cell.pick) (hne : s.pivot ≠ s.axis)
    (hl : SubAt D (rat b) s.cell.lower) (hu : SubAt D s.cell.frame (rat g))
    (hC : D ≤ C) (ht : s.Turn f C d True) (hd : d ≤ D) :
    (G).gap (raw g b f D) (raw g b (needle s) D) = D-d := by
  let n := needle s
  have ub : SubAt D n (rat g) := (subAt_of_deck_le (deck_needle_le hs) _).trans hu
  change (G).gap (slice g b D (deck f)) (slice g b D (deck n)) = _
  rw [gap_eq_cost_sup _ (slice_valid _ _ hD _) (slice_valid _ _ hD _), sup_comm,
    ← slice_sup _ _ (deck_le_span.trans ub.span),
    cost_slice_deck h hD (hl.trans (subAt_of_deck_le (le_needle hs ha) _)) ub,
    show fare g n = fare g s.cell.frame + 1 from hs.fare_erase ..]
  have e : slice g b D (sheet s.cell (s.two 0 D) ⊔ deck f) = slice g b D (deck n ⊔ deck f) := by
    rw [slice,sup_right_comm,sheet_needle hs ha hne,sup_right_comm]
    rfl
  rw [← e, ← (Turn_bill h hD hl hu hC ht le_rfl ⟨hD,le_rfl⟩).2 trivial, zero_add,
    min_eq_left hd]
  ring

namespace Plot

open Classical

variable {y : Traj p ι} {J : Pin} {B : ℝ} {m : Micro} {u : ℝ}
  (P : Plot y J B m u)

local notation "L" => Rates.span m u

/-- Frame of the low-cost ray. -/
def pick (v : ℝ) : Fr p ι := if J.On p v then needle (P.spot v) else P.inner v

lemma step_pick : StepOn P.pick (slit p) := by
  exact ((step_on P.op p).pair (P.step_spot.pair P.step)).map
    (fun q => if q.1 then needle q.2.1 else q.2.2)

lemma pick_lower : SubTo L y.M P.pick := by
  intro v hv
  unfold pick
  split
  · obtain ⟨h,k⟩ := P.anchor hv ‹_›
    exact subAt_of_deck_le (k.needle_le h.fit h.axis h.ne) _
  exact P.front v hv

lemma pick_upper : SubTo L P.pick P.inner := by
  intro v hv
  unfold pick
  split
  · obtain ⟨h,_⟩ := P.anchor hv ‹_›
    exact (subAt_of_deck_le (deck_needle_le h.fit) _).trans h.top
  exact SubAt.refl _

lemma bounds : Fr.Bounds P.E.g P.E.b P.pick L :=
  ⟨P.step_pick,P.loB.le,P.hiB.lower.trans (P.center.lower.trans P.pick_lower),
    P.pick_upper.trans (P.back.trans P.loB.upper)⟩

/-- Length of band in clock coordinates. -/
def band (J : Pin) (p : Nat.Primes) (v : ℝ) : ℝ := if J.On p v then 1 else 0

lemma gap_point [Fr.API p] [(fiber p (DA p P.E.Rel)).Laws]
    {t c d x} (h : P.Hit t c d x)
    (ht : t ∈ Set.Icc 0 L) {v} (hv : v ∈ slit p) :
    exp v * (fiber p (DA p P.E.Rel)).gap (P.E.path x.M t v) (P.E.path P.pick t v) =
      t * band J p v - d * J.pitch p v := by
  let D := t * exp (-v)
  have hD : 0 ≤ D := mul_nonneg ht.1 (exp_pos _).le
  have mul : exp v * D = t := by unfold D; rw [exp_neg]; field_simp
  change exp v * (fiber p (DA p (Rel P.E.g P.E.b))).gap
    (raw _ _ (x.M v) D) (raw _ _ (P.pick v) D) = _
  unfold pick band
  split
  next hon =>
    have ha := (P.anchor hv hon).1
    have le : D ≤ L * exp (-v) := mul_le_mul_of_nonneg_right ht.2 (exp_pos _).le
    rw [needle_gap P.loB.le hD ha.fit ha.axis ha.ne
      (((P.hiB.lower v hv).trans ha.bot).mono le)
      ((ha.top.trans ((P.back.trans P.loB.upper) v hv)).mono le)
      (mul_le_mul_of_nonneg_right h.le (exp_pos _).le) (h.turn hv hon)]
    · rw [pitch_on hon, phase, exp_move, mul_sub, mul]
      ring
    · apply le_of_mul_le_mul_left _ (exp_pos v)
      rw [mul, ← mul_assoc, ← exp_move]
      exact (mul_le_mul_of_nonneg_right hon.2 h.depth).trans h.fit
  next hoff =>
    have e : raw P.E.g P.E.b (x.M v) D ≤ raw P.E.g P.E.b (P.inner v) D :=
      shape_mono _ _ (h.clear v hv).span
    rw [pitch_off hoff,(fiber _ _).gap_of_le _ _ e]
    · ring
    all_goals exact slice_valid _ _ hD _

end Plot
end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
