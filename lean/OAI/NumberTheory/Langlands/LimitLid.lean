module

public import OAI.NumberTheory.Langlands.LimitBasic
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.Combinatorics.Langlands.GapSup

/-!
# Observable caps

The limit on points clipped into the interval from the basepoint to a
fixed depth. If negative tails vanish, midpoint lower inequalities carry
through to all observable caps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands
open Filter Topology BT

section
variable {X : Type*} [Lattice X] [Ranked X] [BT X]

def BT.lid (o : X) (t : ℝ) (x : X) : X := (o ⊔ x) ⊓ shift o t

lemma BT.lid_mem (o : X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    lid o t x ∈ Set.Icc o (shift o t) :=
  ⟨le_inf le_sup_left (le_shift _ ht), inf_le_right⟩

lemma BT.gap_lid (o : X) (t) (x : X) : gap (lid o t x) x ≤ gap o x :=
  (gap_mono_left (show lid o t x ≤ o ⊔ x from inf_le_left) _).trans_eq (gap_sup₂_eq _ _)

lemma BT.gap_meet_lid (o x y z : X) (t : ℝ) {a b} (hs : a ≤ 0 ∨ b ≤ 0)
    (hz : shift x a ⊓ shift y b ≤ z) :
    gap (shift (lid o t x) a ⊓ shift (lid o t y) b) (lid o t z)
      ≤ gap o x + gap o y := by
  have h : shift (lid o t x) a ⊓ shift (lid o t y) b ≤ shift o t := by
    rcases hs with h|h
    · exact inf_le_left.trans ((shift_le _ h).trans inf_le_right)
    · exact inf_le_right.trans ((shift_le _ h).trans inf_le_right)
  apply (gap_inf₂_right ..).trans
  rw [gap_eq_zero.mpr h, add_zero]
  apply (gap_anti_right (hz.trans le_sup_right) _).trans
  apply (gap_inf₂ ..).trans
  rw [gap_shift_shift, gap_shift_shift]
  exact add_le_add (BT.gap_lid ..) (BT.gap_lid ..)
end

variable {I : Type*} {U : UFrame I}
  {X : I → Type*} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
  {o x y z : ∀ i, X i} {c : I → ℝ} {t : ℝ}

lemma BT.StdBound.lid (o : ∀ i, X i) (ht : 0 ≤ t) (x : ∀ i, X i) :
    StdBound U o (fun i => lid (o i) t (x i)) :=
  .mk 0 t <| Eventually.of_forall fun _ => by rw [shift_zero]; exact lid_mem _ ht _

/-- Vanishing scaled negative tail. -/
def BT.Dry (U : UFrame I) (o : ∀ i, X i) (c : I → ℝ) (x : ∀ i, X i) : Prop :=
  Tendsto (fun i => c i * gap (o i) (x i)) U.f (𝓝 0)

namespace BTLimit

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] {p : Y} (T : BTLimit U o c p)

def cap (t : ℝ) (x : ∀ i, X i) : Y :=
  T.lim (fun i => lid (o i) t (x i))

lemma lim_scalar (a : ℝ) : T.lim (fun i => shift (o i) a) = shift p a := by
  rw [T.lim_shift (.self ..), T.lim_base]

lemma cap_mem (ht : 0 ≤ t) (x : ∀ i, X i) : T.cap t x ∈ Set.Icc p (shift p t) := by
  constructor
  · exact T.lim_base.ge.trans (T.mono (.self ..) (.lid o ht x)
      (.of_forall fun _ => (lid_mem _ ht _).1))
  · exact (T.mono (.lid o ht x) ((StdBound.self ..).shift t)
      (.of_forall fun _ => (lid_mem _ ht _).2)).trans_eq (T.lim_scalar _)

lemma cap_mono (ht : 0 ≤ t) (h : ∀ᶠ i in U.f, x i ≤ y i) : T.cap t x ≤ T.cap t y :=
  T.mono (.lid o ht x) (.lid o ht y)
    (h.mono fun _ hi => inf_le_inf (sup_le_sup le_rfl hi) le_rfl)

lemma cap_clip {t'} (h : t ≤ t') (ht' : 0 ≤ t') (x : ∀ i, X i) :
    T.cap t x = T.cap t' x ⊓ shift p t := by
  symm
  exact (congrArg (T.cap t' x ⊓ ·) (T.lim_scalar _).symm).trans <|
    (T.lim_inf (.lid o ht' x) ((StdBound.self ..).shift t)).symm.trans (congrArg _ <|
      funext fun _ => by
        simp [lid, inf_assoc, inf_of_le_right (shift_mono_right _ h)])

lemma meet_cap (ht : 0 ≤ t) (hx : Dry U o c x) (hy : Dry U o c y)
    {a b} (hs : a ≤ 0 ∨ b ≤ 0) (hz : ∀ᶠ i in U.f, shift (x i) a ⊓ shift (y i) b ≤ z i) :
    shift (T.cap t x) a ⊓ shift (T.cap t y) b ≤ T.cap t z := by
  let bx := StdBound.lid (U := U) o ht x
  let by' := StdBound.lid (U := U) o ht y
  rw [cap, cap, ← T.lim_shift bx, ← T.lim_shift by', ← T.lim_inf (bx.shift a) (by'.shift b)]
  refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  nth_rw 1 [show (0:ℝ) = 0+0 from (add_zero _).symm]
  unfold Dry at hx hy
  refine le_of_tendsto_of_tendsto (T.tendsto_gap ((bx.shift a).inf (by'.shift b))
    (.lid o ht z)) (hx.add hy) ?_
  filter_upwards [T.nonneg, hz] with i hc hi
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (gap_meet_lid _ _ _ _ _ hs hi) hc

lemma apt_cap [∀ i, Charted (X i)] [Charted Y]
    (ht : 0 ≤ t) (hx : Dry U o c x) (hy : Dry U o c y)
    {r : Ramp} (hr : r 0 ≤ 0)
    (hz : ∀ᶠ i in U.f, apt (x i) (y i) r ≤ z i) :
    apt (T.cap t x) (T.cap t y) r ≤ T.cap t z := by
  apply (isLUB_apt ..).2
  rintro _ ⟨s,rfl⟩
  refine T.meet_cap ht hx hy ?_ (hz.mono fun _ hi => le_trans
    ((isLUB_apt ..).1 ⟨s,rfl⟩) hi)
  rcases le_total s 0 with hs|hs
  · exact .inl ((r.monotone hs).trans hr)
  · exact .inr (by linarith [r.sub_le hs])

lemma interp_cap [∀ i, Flat (X i)] [Flat Y]
    [∀ i, MetricSpace (X i)] [∀ i, BTMetric (X i)] [MetricSpace Y] [BTMetric Y]
    (ht : 0 ≤ t) (hx : Dry U o c x) (hy : Dry U o c y)
    {a} (hz : ∀ᶠ i in U.f, interp (x i) (y i) a ≤ z i) :
    interp (T.cap t x) (T.cap t y) a ≤ T.cap t z := by
  simp only [interp_eq_apt] at hz ⊢
  refine T.apt_cap ht hx hy ?_ hz
  change (1 - _) * (0:ℝ) + _ * (0:ℝ) ≤ 0
  simp

end OAI.NumberTheory.Langlands.BTLimit
