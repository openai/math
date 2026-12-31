module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Split
import Mathlib.MeasureTheory.Group.Integral

/-!
# Split superadditivity

A partial charge integrates the excess of image over target, after cutting
down the source and raising the target by specified carrier cuts. If both
are cube cuts, this construction localizes under erosion. In particular
the charge is superadditive over box splits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
theorem gap_split {L : Type} [Lattice L] [Ranked L] (f : RMap L) (x y r) :
    gap (f.img (x⊓r)) y + gap (f.img x) (y⊔r) ≤ gap (f.img x) y := by
  have h : f.img (x⊓r) ≤ f.img x ⊓ (y⊔r) :=
    le_inf (f.img_mono inf_le_left)
      ((f.img_le _).trans (inf_le_right.trans le_sup_right))
  refine (add_le_add_left (gap_mono_left h _) _).trans ?_
  unfold gap
  rw [inf_assoc,inf_eq_right.mpr (show y ≤ y ⊔ r from le_sup_left)]
  exact le_of_eq (by ring)

/-- Measurable gaps between monotone cuts. -/
theorem measurable_gap {L : Type} [Lattice L] [Ranked L] {x y : ℝ → L}
    (hx : Monotone x) (hy : Monotone y) :
    Measurable (fun t => gap (x t) (y t)) :=
  (Monotone.measurable (f := fun t => rk (x t)) (fun _ _ h => rk_mono (hx h))).sub
    (Monotone.measurable (f := fun t => rk (x t ⊓ y t))
      (fun _ _ h => rk_mono (inf_le_inf (hx h) (hy h))))

namespace Family

variable (F : Family D) (w z : Vec I) (l : List (Label D I)) (c : ℝ)


/-- Image excess from cube cut to cube cut. -/
def flow (x y : Set (I → ℝ)) :=
  gap (((F.box w).tests l).img ((F.box w).cube.cut x)) ((F.box w).cube.cut y)

theorem flow_split {u v : Vec I} {i} (s : Split u v w i) {x y}
    (hx : UpperEvent x) (hy : UpperEvent y) :
    F.flow u l x y + F.flow v l (erode x i (u i)) (erode y i (u i)) ≤ F.flow w l x y := by
  have hw : u i ≤ w i := by rw [← s.add]; exact le_add_of_nonneg_right (v.pos i).le
  let E := F.initial s.left hw
  let R := F.erosion s.right (u i) (w i) (u.pos i).le le_rfl (by linarith only [s.add])
  have left {x} (h : UpperEvent x) :
      E.lift ((F.box u).cube.cut x) = (F.box w).cube.cut x ⊓ (F.box w).axis i (u i) := by
    conv_lhs => rw [← erode_zero x i]
    exact (E.cube h).trans (by simp)
  have right {x} (h : UpperEvent x) :
      R.lift ((F.box v).cube.cut (erode x i (u i))) =
        (F.box w).cube.cut x ⊔ (F.box w).axis i (u i) :=
    (R.cube h).trans (by rw [Box.axis_width,inf_top_eq])
  unfold flow
  rw [← E.gap_lift, E.img_tests, left hx,left hy, Box.axis_zero,sup_bot_eq,
    ← R.gap_lift, R.img_tests,right hx,right hy,RMap.img_sup,sup_assoc,
    sup_eq_right.mpr (RMap.img_le ..)]

  rw [gap_inf_right ((RMap.img_le ..).trans inf_le_right),
    gap_sup_left le_sup_right]
  exact gap_split ..

def rate (p q : (F.box w).L) (t) :=
  gap (((F.box w).tests l).img ((F.cost w z).cut (t+c) ⊓ p)) ((F.cost w z).cut t ⊔ q)

theorem rate_int (p q) : Integrable (F.rate w z l c p q) := by
  refine (((roll c (F.cost w z)).int (F.cost w z))).mono ?_ (.of_forall fun t => ?_)
  · apply Measurable.aestronglyMeasurable
    apply measurable_gap
    · exact fun _ _ h => RMap.img_mono _ (inf_le_inf
        ((F.cost w z).mono (by linarith)) le_rfl)
    · exact fun _ _ h => sup_le_sup ((F.cost w z).mono h) le_rfl
  · simp only [rate,Real.norm_eq_abs,abs_of_nonneg (gap_nonneg ..),Flag.cut_roll]
    exact (gap_anti_right le_sup_left _).trans
      (gap_mono_left ((RMap.img_le ..).trans inf_le_left) _)

def charge (p q : (F.box w).L) :=
  (∫ t, F.rate w z l c p q t) / (F.field w).vol

theorem charge_mul (p q) :
    F.charge w z l c p q * (F.field w).vol = ∫ t, F.rate w z l c p q t :=
  div_mul_cancel₀ _ (F.field w).pos.ne'


theorem charge_nonneg (p q) : 0 ≤ F.charge w z l c p q :=
  div_nonneg (integral_nonneg_of_ae (.of_forall fun _ => gap_nonneg ..)) (F.field w).pos.le

@[simp] theorem charge_full : F.charge w z l c ⊤ ⊥ = F.pay w z l c := by
  apply mul_right_cancel₀ (F.field w).pos.ne'
  rw [F.charge_mul,pay,acts,Ground.pay_mul]
  simp only [rate,inf_top_eq,sup_bot_eq]

theorem charge_pair (p) :
    F.charge w z l c p ⊥ + F.charge w z l c ⊤ p ≤ F.pay w z l c := by
  rw [← F.charge_full,charge,charge,charge,← add_div,
    ← integral_add (F.rate_int ..) (F.rate_int ..)]
  refine div_le_div_of_nonneg_right (integral_mono
    ((F.rate_int ..).add (F.rate_int ..)) (F.rate_int ..) (fun t => ?_)) (F.field w).pos.le
  simp only [rate,inf_top_eq,sup_bot_eq]
  exact gap_split ..

abbrev piece (x y : Set (I → ℝ)) := F.charge w z l c ((F.box w).cube.cut x) ((F.box w).cube.cut y)

theorem rate_flow {x y} (hx : UpperEvent x) (hy : UpperEvent y) (t) :
    F.rate w z l c ((F.box w).cube.cut x) ((F.box w).cube.cut y) t =
      F.flow w l (z.sub (t+c) ∩ x) (z.sub t ∪ y) := by
  rw [flow,Grid.cut_inter _ (z.upper _) hx,Grid.cut_union _ (z.upper _) hy]; rfl


theorem piece_split {u v : Vec I} {i} (s : Split u v w i)
    {x y} (hx : UpperEvent x) (hy : UpperEvent y) :
    F.piece u z l c x y * u i +
      F.piece v z l c (erode x i (u i)) (erode y i (u i)) * v i ≤
      F.piece w z l c x y * w i := by
  have hu : u i * ((F.field w).vol / w i) = (F.field u).vol := by
    rw [← F.vol_div s.left,mul_div_cancel₀ _ (u.pos i).ne']
  have hv : v i * ((F.field w).vol / w i) = (F.field v).vol := by
    rw [← F.vol_div s.right,mul_div_cancel₀ _ (v.pos i).ne']
  apply (mul_le_mul_iff_left₀ (div_pos (F.field w).pos (w.pos i))).mp
  unfold piece
  rw [add_mul,mul_assoc,hu,mul_assoc _ (v i),hv,mul_assoc _ (w i),
    mul_div_cancel₀ _ (w.pos i).ne', F.charge_mul,F.charge_mul,F.charge_mul,
    ← integral_add_right_eq_self (F.rate v z l c _ _) (-(z i * u i)),
    ← integral_add (F.rate_int ..) ((F.rate_int ..).comp_add_right _)]
  apply integral_mono ((F.rate_int ..).add ((F.rate_int ..).comp_add_right _)) (F.rate_int ..)
  intro t
  simp only [Pi.add_apply]
  rw [F.rate_flow _ _ _ _ hx hy,
    F.rate_flow _ _ _ _ (upper_erode hx ..) (upper_erode hy ..), F.rate_flow _ _ _ _ hx hy,
    ← sub_eq_add_neg, sub_add_eq_add_sub, ← erode_sub, ← erode_sub]
  exact F.flow_split _ _ s ((z.upper _).inter hx) ((z.upper _).union hy)


theorem pay_split {u v : Vec I} {i} (s : Split u v w i) :
    F.pay u z l c * u i + F.pay v z l c * v i ≤ F.pay w z l c * w i := by
  simpa [piece,erode] using F.piece_split w z l c s .univ .empty

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
