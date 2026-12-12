module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

class Ledger (X : Type*) (H : outParam (Type*)) [Lattice X]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] where
  vol : X → H
  vol_strictMono : StrictMono vol
  vol_sup_add_vol_inf (x y : X) : vol (x ⊔ y) + vol (x ⊓ y) = vol x + vol y
  shift : X → ℝ → X
  shift_zero (x : X) : shift x 0 = x
  shift_shift (x : X) (s t : ℝ) : shift (shift x s) t = shift x (s + t)
  shift_mono_left (s : ℝ) : Monotone (fun x => shift x s)
  shift_mono_right (x : X) : Monotone (shift x)
  vol_shift_sub (x y : X) (s : ℝ) : vol (shift x s) - vol (shift y s) = vol x - vol y

export Ledger (vol vol_strictMono vol_sup_add_vol_inf shift shift_zero shift_shift
  shift_mono_left shift_mono_right vol_shift_sub)
attribute [simp] shift_zero

class Book (X : Type*) [Lattice X] extends Ledger X ℝ where
  vol_shift (x : X) (s : ℝ) : vol (shift x s) = vol x + s

export Book (vol_shift)

variable {X : Type*} [Lattice X]

section defs

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Ledger X H]

/-- Directed gap `Δ(x,y)`; the gain from adjoining x to y. -/
def gap (x y : X) : H := vol (x ⊔ y) - vol y

/-- ShiftedLattice of the movement x to y at strike s. -/
def call (x y : X) (s : ℝ) : H := gap y (shift x s)

/-- Interleaving at cost R. We use this mostly for R ≥ 0. -/
def Strip (x y : X) (R : ℝ) : Prop := x ≤ shift y R ∧ y ≤ shift x R

/-- Clip x to an R-strip about y. -/
def clip (x y : X) (R : ℝ) : X := (x ⊓ shift y R) ⊔ shift y (-R)

end defs

/-- ShiftedLattice-integrability. -/
class Light (X : Type*) [Lattice X] [Book X] : Prop where
  integrable_call (x y : X) : IntegrableOn (call x y) (Ioi 0)

export Light (integrable_call)

class Priced (X : Type*) [Lattice X] [Book X] [MetricSpace X] : Prop extends Light X where
  dist_sq (x y : X) :
    dist x y ^ 2 = 2 * ∫ s in Ioi 0, call x y s + call y x s

/-- Directed upper-tail distance. -/
def tail [Book X] (x y : X) (s : ℝ) : ℝ := √(2 * ∫ t in Ioi s, call x y t)

section ledger

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Ledger X H]
variable {x y z w : X} {r s t : ℝ}

theorem vol_mono : Monotone (vol : X → H) := vol_strictMono.monotone

theorem eq_of_le_of_vol (h : x ≤ y) (h' : vol y ≤ vol x) : x = y := by
  rcases h.eq_or_lt with h|h
  · exact h
  · exact (not_lt_of_ge h' (vol_strictMono h)).elim

theorem gap_nonneg (x y : X) : 0 ≤ gap x y :=
  sub_nonneg.mpr (vol_mono le_sup_right)

@[simp] theorem gap_eq_zero : gap x y = 0 ↔ x ≤ y := by
  rw [gap, sub_eq_zero]
  constructor
  · intro h
    exact sup_eq_right.mp (eq_of_le_of_vol le_sup_right h.le).symm
  · intro h
    rw [sup_eq_right.mpr h]

@[simp] theorem gap_le_zero : gap x y ≤ 0 ↔ x ≤ y := by
  rw [← gap_eq_zero (x := x)]
  exact ⟨fun h => h.antisymm (gap_nonneg ..), Eq.le⟩

@[simp] theorem gap_self (x : X) : gap x x = 0 := gap_eq_zero.mpr le_rfl

theorem gap_add_vol (x y : X) : gap x y + vol y = vol (x ⊔ y) := sub_add_cancel ..

theorem gap_eq_sub (h : y ≤ x) : gap x y = vol x - vol y := by
  rw [gap, sup_eq_left.mpr h]

theorem vol_sub_le_gap (x y : X) : vol x - vol y ≤ gap x y :=
  sub_le_sub_right (vol_mono le_sup_left) _

theorem gap_sub_gap (x y : X) : gap x y - gap y x = vol x - vol y := by
  rw [gap, gap, sup_comm]
  abel

theorem gap_eq_inf (x y : X) : gap x y = vol x - vol (x ⊓ y) := by
  rw [gap, sub_eq_sub_iff_add_eq_add]
  exact vol_sup_add_vol_inf ..

@[simp] theorem gap_sup (x y : X) : gap (x ⊔ y) y = gap x y := by
  rw [gap_eq_sub le_sup_right]
  rfl

@[simp] theorem gap_inf (x y : X) : gap x (x ⊓ y) = gap x y := by
  rw [gap_eq_sub inf_le_left, gap_eq_inf]

theorem gap_mono_left (h : x ≤ y) (z : X) : gap x z ≤ gap y z :=
  sub_le_sub_right (vol_mono (sup_le_sup_right h _)) _

theorem gap_anti_right (x : X) (h : y ≤ z) : gap x z ≤ gap x y := by
  rw [gap_eq_inf, gap_eq_inf]
  exact sub_le_sub_left (vol_mono (inf_le_inf_left _ h)) _

theorem gap_triangle (x y z : X) : gap x z ≤ gap x y + gap y z := by
  calc
    _ ≤ gap (x ⊔ (y ⊔ z)) z := gap_mono_left le_sup_left _
    _ = gap x (y ⊔ z) + gap y z := by
      rw [gap_eq_sub (le_sup_right.trans le_sup_right), gap, gap, sub_add_sub_cancel]
    _ ≤ _ := by gcongr; exact gap_anti_right _ le_sup_left

theorem gap_sup_add_gap_inf (x y z w : X) :
    gap (x ⊔ y) (z ⊔ w) + gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w := by
  unfold gap
  rw [sub_add_sub_comm, vol_sup_add_vol_inf z w,
      sub_add_sub_comm (vol (x ⊔ z)), ← vol_sup_add_vol_inf (x ⊔ z) (y ⊔ w),
      sup_sup_sup_comm x y z w]
  gcongr
  apply vol_mono
  exact sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)

theorem gap_sup_le (x y z w : X) :
    gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

theorem gap_inf_le (x y z w : X) :
    gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w :=
  (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

@[simp] theorem shift_neg_cancel (x : X) (s : ℝ) : shift (shift x s) (-s) = x := by
  rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] theorem neg_shift_cancel (x : X) (s : ℝ) : shift (shift x (-s)) s = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

@[simp] theorem shift_le_shift_iff : shift x s ≤ shift y s ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => shift_mono_left s h⟩
  simpa only [shift_neg_cancel] using shift_mono_left (-s) h

theorem le_shift (x : X) (hs : 0 ≤ s) : x ≤ shift x s := by
  simpa only [shift_zero] using shift_mono_right x hs

theorem shift_le (x : X) (hs : s ≤ 0) : shift x s ≤ x := by
  simpa only [shift_zero] using shift_mono_right x hs

theorem shift_neg_le_iff : shift x (-s) ≤ y ↔ x ≤ shift y s := by
  rw [← shift_le_shift_iff (s := s), neg_shift_cancel]

theorem le_shift_neg_iff : x ≤ shift y (-s) ↔ shift x s ≤ y := by
  rw [← shift_le_shift_iff (s := s), neg_shift_cancel]

def shiftIso (s : ℝ) : X ≃o X where
  toFun x := shift x s
  invFun x := shift x (-s)
  left_inv _ := shift_neg_cancel ..
  right_inv _ := neg_shift_cancel ..
  map_rel_iff' := shift_le_shift_iff

theorem shift_sup (x y : X) (s : ℝ) :
    shift (x ⊔ y) s = shift x s ⊔ shift y s :=
  (shiftIso s).map_sup x y

theorem shift_inf (x y : X) (s : ℝ) :
    shift (x ⊓ y) s = shift x s ⊓ shift y s :=
  (shiftIso s).map_inf x y

@[simp] theorem gap_shift (x y : X) (s : ℝ) :
    gap (shift x s) (shift y s) = gap x y := by
  rw [gap, ← shift_sup, vol_shift_sub]
  rfl

theorem call_eq_gap (x y : X) (s : ℝ) : call x y s = gap (shift y (-s)) x := by
  rw [call, ← gap_shift y _ (-s), shift_neg_cancel]

theorem call_nonneg (x y : X) (s : ℝ) : 0 ≤ call x y s := gap_nonneg ..

@[simp] theorem call_zero (x y : X) : call x y 0 = gap y x := by
  rw [call, shift_zero]

@[simp] theorem call_eq_zero : call x y s = 0 ↔ y ≤ shift x s :=
  gap_eq_zero

theorem call_anti_left (h : x ≤ y) (z : X) (s : ℝ) :
    call y z s ≤ call x z s := gap_anti_right _ (shift_mono_left s h)

theorem call_mono_right (x : X) (h : y ≤ z) (s : ℝ) :
    call x y s ≤ call x z s := gap_mono_left h _

theorem call_anti (x y : X) : Antitone (call x y) :=
  fun _ _ h => gap_anti_right _ (shift_mono_right x h)

theorem call_shift_left (x y : X) (s t : ℝ) :
    call (shift x s) y t = call x y (t + s) := by
  rw [call, shift_shift, add_comm]; rfl

theorem call_shift_right (x y : X) (s t : ℝ) :
    call x (shift y s) t = call x y (t - s) := by
  rw [call_eq_gap, shift_shift, call_eq_gap, neg_sub, sub_eq_add_neg]

@[simp] theorem call_shift (x y : X) (s t : ℝ) :
    call (shift x s) (shift y s) t = call x y t := by
  rw [call_shift_left, call_shift_right, add_sub_cancel_right]

theorem call_triangle (x y z : X) (s t : ℝ) :
    call x z (s + t) ≤ call x y s + call y z t := by
  unfold call
  rw [← shift_shift, ← gap_shift y _ t, add_comm]
  exact gap_triangle ..

theorem call_sup_add_call_inf (x y z w : X) (s : ℝ) :
    call (x ⊔ y) (z ⊔ w) s + call (x ⊓ y) (z ⊓ w) s ≤ call x z s + call y w s := by
  rw [call, call, shift_sup, shift_inf]
  exact gap_sup_add_gap_inf ..

theorem call_sup_le (x y z w : X) (s : ℝ) :
    call (x ⊔ y) (z ⊔ w) s ≤ call x z s + call y w s := by
  rw [call, shift_sup]
  exact gap_sup_le ..

theorem call_inf_le (x y z w : X) (s : ℝ) :
    call (x ⊓ y) (z ⊓ w) s ≤ call x z s + call y w s := by
  rw [call, shift_inf]
  exact gap_inf_le ..

theorem call_of_le (h : y ≤ x) (hs : 0 ≤ s) : call x y s = 0 :=
  call_eq_zero.mpr (h.trans (le_shift x hs))

theorem call_self_of_nonneg (x : X) (hs : 0 ≤ s) : call x x s = 0 :=
  call_of_le le_rfl hs

theorem call_reflect (x y : X) (s : ℝ) :
    call x y s - call y x (-s) = vol y - vol (shift x s) := by
  rw [call_eq_gap y x, neg_neg, call, gap_sub_gap]

theorem call_sup (x y : X) (hs : 0 ≤ s) :
    call x (x ⊔ y) s = call x y s := by
  unfold call gap
  rw [sup_comm x, sup_assoc, sup_eq_right.mpr (le_shift x hs)]

theorem call_inf (x y : X) (hs : 0 ≤ s) :
    call (x ⊓ y) y s = call x y s := by
  rw [call, gap_eq_inf, shift_inf, inf_comm (shift x s), ← inf_assoc,
      inf_eq_left.mpr (le_shift y hs), call, gap_eq_inf]

/-- The cost of the sorted pair. -/
theorem call_inf_sup (x y : X) (hs : 0 ≤ s) :
    call (x ⊓ y) (x ⊔ y) s = call x y s + call y x s := by
  rw [← call_inf x y hs, ← call_inf y x hs, inf_comm y]
  unfold call gap
  set q := shift (x ⊓ y) s
  have h : (x ⊔ q) ⊓ (y ⊔ q) = q := by
    refine le_antisymm ?_ (le_inf le_sup_right le_sup_right)
    rw [show q = shift x s ⊓ shift y s from shift_inf ..]
    exact inf_le_inf (sup_le (le_shift _ hs) inf_le_left)
      (sup_le (le_shift _ hs) inf_le_right)
  rw [sub_add_sub_comm, add_comm (vol (y ⊔ q)), ← vol_sup_add_vol_inf,
      sup_sup_sup_comm x q, sup_idem, h]
  abel

theorem Strip.refl (x : X) (hs : 0 ≤ s) : Strip x x s :=
  ⟨le_shift x hs, le_shift x hs⟩

theorem Strip.symm (h : Strip x y s) : Strip y x s := ⟨h.2, h.1⟩

theorem Strip.lower (h : Strip x y s) : shift y (-s) ≤ x :=
  shift_neg_le_iff.mpr h.2

theorem Strip.mono (h : Strip x y s) (hst : s ≤ t) : Strip x y t :=
  ⟨h.1.trans (shift_mono_right _ hst), h.2.trans (shift_mono_right _ hst)⟩

theorem Strip.trans (h : Strip x y s) (h' : Strip y z t) : Strip x z (s + t) := by
  constructor
  · rw [add_comm, ← shift_shift]
    exact h.1.trans (shift_mono_left _ h'.1)
  · rw [← shift_shift]
    exact h'.2.trans (shift_mono_left _ h.2)

theorem strip_iff : Strip x y s ↔ call y x s = 0 ∧ call x y s = 0 := by
  simp [Strip]

@[simp] theorem strip_zero : Strip x y 0 ↔ x = y := by
  simp only [Strip, shift_zero, le_antisymm_iff.symm]

theorem Strip.clip_eq (h : Strip x y s) : clip x y s = x := by
  rw [clip, inf_eq_left.mpr h.1, sup_eq_left.mpr h.lower]

theorem clip_strip (x y : X) (hs : 0 ≤ s) : Strip (clip x y s) y s :=
  ⟨sup_le inf_le_right (shift_mono_right _ (by linarith)),
    shift_neg_le_iff.mp le_sup_right⟩

theorem call_clip_right (x y : X) (s : ℝ) (ht : 0 ≤ t) :
    call x (clip x y s) t = call x y (t + s) := by
  rw [← call_sup _ _ ht, clip, ← sup_assoc,
      sup_eq_left.mpr (inf_le_left (a := x) (b := shift y s)), call_sup _ _ ht,
      call_shift_right, sub_neg_eq_add]

theorem call_clip_left (x y : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    call (clip x y s) x t = call y x (t + s) := by
  have h : clip x y s ⊓ x = shift y s ⊓ x :=
    (inf_le_inf_right _ (clip_strip x y hs).1).antisymm
      (le_inf (inf_comm _ x ▸ le_sup_left (a := x ⊓ shift y s)) inf_le_right)
  rw [← call_inf _ _ ht, h, call_inf _ _ ht, call_shift_left]

end ledger

section book

variable [Book X] {x y z : X} {s t : ℝ}

theorem call_sub_le (x y : X) (h : s ≤ t) :
    call x y s - call x y t ≤ t - s := by
  have h' := call_anti y x (neg_le_neg h)
  have hs := call_reflect x y s
  have ht := call_reflect x y t
  rw [vol_shift] at hs ht
  linarith

theorem lipschitz_call (x y : X) : LipschitzWith 1 (call x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t s (le_of_not_ge h)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (call_anti x y h)),
    NNReal.coe_one, one_mul, dist_comm, Real.dist_eq]
  exact (call_sub_le x y h).trans (le_abs_self _)

@[fun_prop] theorem continuous_call (x y : X) : Continuous (call x y) :=
  (lipschitz_call x y).continuous

theorem call_self (x : X) (s : ℝ) :
    call x x s = max (-s) 0 := by
  rcases le_total 0 s with h|h
  · rw [call_self_of_nonneg x h, max_eq_right (neg_nonpos.mpr h)]
  · have href := call_reflect x x s
    rw [call_self_of_nonneg x (neg_nonneg.mpr h), vol_shift] at href
    rw [max_eq_left (neg_nonneg.mpr h)]
    linarith

theorem Strip.nonneg (h : Strip x y s) : 0 ≤ s := by
  have hx := vol_mono h.1
  have hy := vol_mono h.2
  rw [vol_shift] at hx hy
  linarith

end book

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
