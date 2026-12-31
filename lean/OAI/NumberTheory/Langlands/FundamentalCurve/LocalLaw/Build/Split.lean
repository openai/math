module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.BoxCost

/-!
# Splitting an axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
omit [Fintype I] in
/-- Same widths except on one axis. -/
def Agree (u w : Vec I) (i : I) := ∀ j, j ≠ i → u j = w j

/-- Two-piece axis split. -/
structure Split (u v w : Vec I) (i : I) : Prop where
  left : Agree u w i
  right : Agree v w i
  add : u i + v i = w i

variable {u v w : Vec I} {i : I}

open Classical

def Vec.set (w : Vec I) (i : I) (a : ℝ) (h : 0 < a) : Vec I where
  val j := if j = i then a else w j
  pos j := by split; exact h; exact w.pos j

omit [Fintype I] in
@[simp] theorem Vec.set_eq (w : Vec I) (i a h) : w.set i a h i = a := ite_eq_left rfl

omit [Fintype I] in
theorem Vec.agree (w : Vec I) (i a h) : Agree (w.set i a h) w i :=
  fun _ k => ite_eq_right k

omit [Fintype I] in
theorem Agree.trans (h : Agree u v i) (k : Agree v w i) : Agree u w i :=
  fun _ a => (h _ a).trans (k _ a)

omit [Fintype I] in
theorem Agree.symm (h : Agree u v i) : Agree v u i :=
  fun _ a => (h _ a).symm

def erode (s : Set (I → ℝ)) (i : I) (a : ℝ) : Set (I → ℝ) :=
  {x | x - Pi.single i a ∈ s}


omit [Fintype I] in
@[simp] theorem erode_zero (s) (i : I) : erode s i 0 = s := by simp [erode]

omit [Fintype I] in
theorem upper_erode {s} (h : UpperEvent s) (i : I) (a) : UpperEvent (erode s i a) :=
  h.preimage (f := fun x : I → ℝ => x - (Pi.single i a : I → ℝ)) (Measurable.of_eval fun _ =>
    (measurable_pi_apply _).sub measurable_const)
    fun _ _ h _ => sub_le_sub_right (h _) _

theorem erode_sub (z : Vec I) (t i a) : erode (z.sub t) i a = z.sub (t - z i*a) := by
  ext x
  have h : z.linear (x - Pi.single i a) = z.linear x - z i*a := by
    simp only [Vec.linear,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (f := fun j => z j * (Pi.single i a : I → ℝ) j)]
    · rw [Pi.single_eq_same]
    · exact fun _ _ k => by rw [Pi.single_eq_of_ne k, mul_zero]
    · simp
  change -t ≤ z.linear (x-_) ↔ -_ ≤ z.linear x
  rw [h]
  constructor <;> intro <;> linarith

namespace Family

variable (F : Family D)

theorem vol_div (h : Agree u w i) :
    (F.field u).vol / u i = (F.field w).vol / w i := by
  rw [F.vol_eq, F.vol_eq, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    mul_div_cancel_right₀ _ (u.pos i).ne', ← Finset.prod_erase_mul _ w.val (Finset.mem_univ i),
    mul_div_cancel_right₀ _ (w.pos i).ne']
  exact Finset.prod_congr rfl fun _ hj => h _ (Finset.mem_erase.mp hj).1


def erosion (h : Agree u w i) (a b) (ha : 0 ≤ a) (hb : b ≤ w i) (eq : u i = b-a) :
    (F.box w).Erosion (F.box u) i a b :=
  (F.good.erode _ w.pos _ u.pos i a b ha hb eq h).some

def initial (h : Agree u w i) (k : u i ≤ w i) :
    (F.box w).Erosion (F.box u) i 0 (u i) :=
  F.erosion h _ _ le_rfl k (sub_zero _).symm

theorem lift_cut {a b} (E : (F.box w).Erosion (F.box u) i a b) (z : Vec I) (t) :
    E.lift ((F.cost u z).cut (t - z i*a)) =
      ((F.cost w z).cut t ⊓ (F.box w).axis i b) ⊔ (F.box w).axis i a := by
  rw [F.cut,F.cut, ← erode_sub]
  exact E.cube (z.upper t)

theorem axis_rank (w : Vec I) (i : I) {t} (ht : 0 ≤ t) (hw : t ≤ w i) :
    rk ((F.box w).axis i t) = (F.field w).vol / w i * t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  let E := F.erosion (w.agree i t ht) 0 t le_rfl hw (by simp)
  rw [← E.top,E.rk_lift,Box.axis_zero,rk_bot,add_zero, ← F.vol_div (w.agree i t ht),
    Vec.set_eq,div_mul_cancel₀ _ ht.ne']
  rfl

end Family

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
