module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Socket.Screen
import OAI.NumberTheory.Langlands.GaloisReciprocity.Visor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Socket prefixes

Assembly: constructing crop beams, and splitting along masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections _root_.MeasureTheory OrderDual
open scoped NNReal

namespace Socket

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {V : Socket k b}

namespace Cut

variable {h : Context V} {X Y : Shape K} {A B C : Alphabet} {w : ℝ}

private theorem narrow (m : Y.Starts X) (hw : X.thick.mass < w) : Y.thick.mass < w :=
  (Seat.mass_le m).trans_lt hw

section
variable (m : Y.Starts X)

def into (y : Cut h Y A) : Cut h X A :=
  ⟨_, h.ok.into m y.mem⟩

def crop (x : Cut h X A) : Cut h Y A :=
  ⟨_, h.ok.crop m x.mem⟩

theorem ink_into (hw : X.thick.mass < w) (y : Cut h Y A) :
    (into m y).ink w = y.ink w :=
  h.hk.resize_eq _ (h.hk.read_widen m y.read) (max_lt hw hw)

theorem ink_crop (hw : X.thick.mass < w) (x : Cut h X A) :
    (crop m x).ink w = x.ink w ⊓ k.slot (b.r.tile A) w Y.thick :=
  h.hk.crop_eq' x.read m hw

theorem occ_into (y : Cut h Y A) : (into m y).occ =ᵐ[K.κ] y.occ := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  exact (h.hk.occ_congr (into m y).read (h.hk.read_widen m y.read) hw (ink_into m hw y)).trans
    (h.hk.occ_widen m y.read)

theorem occ_crop (x : Cut h X A) :
    ∀ᵐ z ∂K.κ, Y.thick z = X.thick z → (crop m x).occ z = x.occ z :=
  h.hk.occ_crop x.read _

theorem adj : GaloisConnection (into m (h := h) (A := A)) (crop m) := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  intro y x
  rw [← ink_le hw, ink_into m hw, ← ink_le (narrow m hw), ink_crop m hw,
    le_inf_iff, and_iff_left (y.read.le_slot (narrow m hw))]

theorem crop_into (y : Cut h Y A) : crop m (into m y) = y := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext (narrow m hw)
  rw [ink_crop m hw, ink_into m hw, inf_eq_left.mpr (y.read.le_slot (narrow m hw))]

theorem into_crop (x : Cut h X A) : into m (crop m x) = into m ⊤ ⊓ x := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext hw
  rw [ink_inf, ink_into m hw, ink_into m hw, ink_crop m hw, ink_top (narrow m hw), inf_comm]

theorem into_push (p : Port A B) (y : Cut h Y A) :
    into m (push p y) = push p (into m y) := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext hw
  rw [ink_into m hw, ink_push, ink_push, ink_into m hw]

theorem crop_push (p : Port A B) (x : Cut h X A) :
    crop m (push p x) = push p (crop m x) := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext (narrow m hw)
  rw [ink_crop m hw, ink_push, ink_push, ink_crop m hw, k.laceAt_inf, k.laceAt_slot]

theorem crop_st (d : S.Cut A) : crop m (st h X d) = st h Y d := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext (narrow m hw)
  rw [ink_crop m hw, ink_st h hw, ink_st h (narrow m hw), inf_right_comm,
    inf_eq_right.mpr (h.hk.slot_mono _ ((Side.low.mass_nonneg X.thick).trans hw.le) m)]

private theorem sub_inf_le {L : Type*} [Lattice L] [Ranked L] {x y : L} (e : x ≤ y) (z : L) :
    rk (y ⊓ z) - rk (x ⊓ z) ≤ rk y - rk x := by
  linarith [rk_mono (sup_le_sup e (le_refl z)), rk_sup_add_rk_inf y z, rk_sup_add_rk_inf x z]

theorem bound_crop : ∃ C, 0 ≤ C ∧ RankBound (crop m (h := h) (A := A)) C := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  obtain ⟨c, hc, hc'⟩ := bound_ink (h := h) (A := A) hw
  obtain ⟨d, hd, hd'⟩ := lower_ink (h := h) (A := A) (narrow m hw)
  refine ⟨_, mul_nonneg hd hc, fun x y e ↦ ?_⟩
  refine (hd' _ _ ((adj m).monotone_u e)).trans ?_
  rw [ink_crop m hw, ink_crop m hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sub_inf_le ((ink_le hw).mpr e) _).trans (hc' e)) hd

variable [LengthComplete R.G]

theorem crop_hull {p : Port A C} {q : Port B C} (hpq : p.Apart q)
    (x : Cut h X A) (d : S.Cut B) :
    crop m (push p x ⊔ push q (st h X d)) = push p (crop m x) ⊔ push q (st h Y d) := by
  -- Intersecting with the prefix shade.
  let v : Visor (screen h X) :=
    ⟨fun _ ↦ into m ⊤, fun r ↦ (into_push m r ⊤).symm.trans (by rw [push_top])⟩
  apply Function.LeftInverse.injective (crop_into m)
  rw [into_crop, (adj m).l_sup, into_push, into_push, ← crop_st m, into_crop, into_crop]
  exact v.cut_hull hpq x d

def beam : Beam (screen h X) (screen h Y) where
  cut := crop m
  monotone {_} := (adj m).monotone_u
  bound _ := bound_crop m
  cut_push := crop_push m
  cut_st := crop_st m
  cut_box {_ _ _ p q} _ x d := by
    change crop m (push p x ⊓ push q (st h X d)) = push p (crop m x) ⊓ push q (st h Y d)
    rw [(adj m).u_inf, crop_push, crop_push, crop_st]
  cut_hull := crop_hull m

end

variable [LengthComplete R.G]

theorem beam_refl (h : Context V) (X : Shape K) :
    beam (.refl X) = Beam.id (screen h X) := by
  apply Beam.ext
  intro A x
  change crop (.refl X) x = x
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext hw
  rw [ink_crop _ hw, inf_eq_left.mpr ((read x).le_slot hw)]

theorem beam_trans (h : Context V) {Z : Shape K} (m : Z.Starts Y) (n : Y.Starts X) :
    beam (h := h) (m.trans n) = (beam m).comp (beam n) := by
  apply Beam.ext
  intro A x
  change crop (m.trans n) x = crop m (crop n x)
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext (narrow (m.trans n) hw)
  rw [ink_crop _ hw, ink_crop m (narrow n hw), ink_crop n hw, inf_assoc,
    inf_eq_right.mpr (h.hk.slot_mono _ ((Side.low.mass_nonneg X.thick).trans hw.le) m)]

omit [LengthComplete R.G] in
theorem occ_support (x : Cut h X A) : ∀ᵐ z ∂K.κ, X.thick z = 0 → x.occ z = 0 :=
  h.hk.occ_support x.read

theorem mask_exact (m : Y.Mask X) : (beam (h := h) m.starts).Exact := by
  intro A
  refine ⟨?_, ?_⟩
  · exact fun _ _ ↦ (adj m.starts).u_inf
  · intro x y
    symm
    let u := crop m.starts (h := h) (A := A)
    have mono : Monotone u := (adj m.starts).monotone_u
    change u x ⊔ u y = u (x ⊔ y)
    apply occ_ext (sup_le (mono le_sup_left) (mono le_sup_right))
    have e : u (x ⊓ y) = u x ⊓ u y := (adj m.starts).u_inf
    have v (x) : ∀ᵐ z ∂K.κ, Y.thick z = X.thick z → (u x).occ z = x.occ z := occ_crop _ _
    filter_upwards [m, occ_support (u x ⊔ u y), occ_support (u (x ⊔ y)), occ_mod (u x) (u y),
      occ_mod x y, v x, v y, v (x ⊔ y), v (x ⊓ y)] with z hz h₁ h₂ hu hxy hx hy hs hi
    by_cases h0 : Y.thick z = 0
    · exact (h₁ h0).trans (h₂ h0).symm
    · specialize hz h0
      rw [← e, hi hz, hx hz, hy hz, ← hxy, add_right_inj] at hu
      exact hu.trans (hs hz).symm

omit [LengthComplete R.G] in
theorem crop_into_apart {Z : Shape K} (m : Y.Starts X) (n : Z.Starts X) (ha : Y.Apart Z)
    (x : Cut h Z A) : crop m (into n x) = ⊥ := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  apply ink_ext (narrow m hw)
  rw [ink_crop m hw, ink_into n hw, ink_bot, Pi.bot_apply]
  exact ((h.hk.slot_disjoint ((Seat.mass_both n m).trans hw.le) ha.symm).mono_left
    (x.read.le_slot (narrow n hw))).eq_bot

omit [LengthComplete R.G] in
theorem occ_ratio (m : Y.Mask X) (x : Cut h X A) :
    ∀ᵐ z ∂K.κ, (crop m.starts x).occ z = x.occ z / X.thick z * Y.thick z := by
  filter_upwards [occ_support (crop m.starts x), occ_crop m.starts x, m] with z hs he hm
  by_cases h0 : Y.thick z = 0
  · rw [hs h0, h0, mul_zero]
  · rw [he (hm h0), ← hm h0, div_mul_cancel₀ _ h0]

variable {ι : Type*} [Fintype ι] {U : ι → Shape K}

omit [LengthComplete R.G] in
theorem occ_sum (m : X.Partition U) (x : Cut h X A) :
    x.occ =ᵐ[K.κ] (∑ i, (crop (m.mask i).starts x).occ : Profile K.G) := by
  filter_upwards [m.ae, occ_support x,
    Filter.eventually_all.mpr (fun i ↦ occ_ratio (m.mask i) x)] with z he hs hm
  simp only [Profile.sum_apply, hm, ← Finset.mul_sum, ← he]
  by_cases h0 : X.thick z = 0
  · rw [hs h0, h0, mul_zero]
  · rw [div_mul_cancel₀ _ h0]

omit [LengthComplete R.G] in
theorem rk_sum (m : X.Partition U) (x : Cut h X A) :
    rk x = ∑ i, X.weights U i * rk (crop (m.mask i).starts x) := by
  rw [rk_eq, X.side.mass_congr (occ_sum m x), Side.mass_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Shape.weights, ← m.side i, ← mass_mul_rk, div_mul_eq_mul_div]

private theorem partition_onto (m : X.Partition U) (u : ∀ i, Cut h (U i) A) :
    ∃ x : Cut h X A, ∀ i, crop (m.mask i).starts x = u i := by
  refine ⟨Finset.univ.sup (fun j ↦ into (m.mask j).starts (u j)), fun i ↦ ?_⟩
  rw [Finset.apply_sup_eq_sup_comp (crop (m.mask i).starts)]
  · simp only [Function.comp_def]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      by_cases hij : i = j
      · subst j
        exact (crop_into ..).le
      · rw [crop_into_apart _ _ (m.apart hij)]
        exact bot_le
    · exact Finset.le_sup_of_le (Finset.mem_univ i) (crop_into _ _).ge
  · exact (mask_exact (m.mask i)).sup
  · exact (beam (m.mask i).starts).cut_bot _

theorem split (h : Context V) (m : X.Partition U) :
    Split (screen h X) (fun i ↦ screen h (U i))
      (fun i ↦ beam (m.mask i).starts) (X.weights U) where
  nonneg i := div_nonneg (U i).mass_nonneg X.mass_nonneg
  pos i e :=
    let hp := (rank_one _).mp e
    div_pos hp (hp.trans_le ((m.mask i).starts.mass (m.side i)))
  rk_eq := rk_sum m
  exact i := mask_exact (m.mask i)
  onto := partition_onto m

end Cut
end Socket
end OAI.NumberTheory.Langlands.GaloisReciprocity
