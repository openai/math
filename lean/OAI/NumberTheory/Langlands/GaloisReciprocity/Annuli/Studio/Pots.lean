module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Taper
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Vector
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI

/-!
# Pottery: single-angle estimates on the digit label
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands.Digit Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio

open Pricing Play

abbrev Vessel (p n : ℕ) [Fact p.Prime] (I : Type) := DRaw p (Vec p n I)

variable {I : Type}

def pot (p n : ℕ) [Fact p.Prime] (t : Taper) (c : I → Shade) (s : ℝ) :
    Vessel p n I :=
  diagonal p fun i j => s * t.shape n (c i) j * logP p

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {t : Taper} {c : I → Shade}

structure Cage (t : Taper) (s : ℝ) (U : Vessel p n I) : Prop where
  hot : pot p n t (fun _ => 2) s ≤ U
  cold : U ≤ pot p n t (fun _ => 0) s

def Swap (t : Taper) (c : I → Shade) (s r : ℝ) (U V : Vessel p n I) (J : ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → boxGap p (qshift q U) V ≤
    boxGap p (qshift q (pot p n t c s)) (pot p n t c r) + J * logP p

variable {s r : ℝ} {U V : Vessel p n I} {J : ℝ}

lemma pot_anti (hs : 0 ≤ s) {c' : I → Shade} (h : c ≤ c') :
    pot p n t c' s ≤ pot p n t c s :=
  blocks_mono fun i => stair.anti fun _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (t.mono _ _ (h i)) hs) (logP_pos p).le

lemma pot_cage (hs : 0 ≤ s) : Cage t s (pot p n t c s) :=
  ⟨pot_anti hs fun i => show (c i).val ≤ 2 by have := (c i).isLt; omega, pot_anti hs fun i => Nat.zero_le _⟩

variable [Fintype I]

lemma pot_lat : IsLat (pot p n t c s) := diagonal.lat _

namespace Cage

lemma bounds (h : Cage t s U) (hs : 0 ≤ s) : Between 0 (s * n * logP p) U :=
  ⟨(diagonal.ge _ (fun _ j => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (t.shape_fin n 2 j).2 hs) (logP_pos p).le)).trans h.hot,
   h.cold.trans (diagonal.le _ fun _ j => mul_nonneg
      (mul_nonneg hs (t.shape_fin n 0 j).1) (logP_pos p).le)⟩

lemma lat (h : Cage t s U) : IsLat U := by
  obtain ⟨_, _, a, _⟩ := (pot_lat (c:=fun _ => 2) (p:=p) (n:=n) (I:=I) (t:=t) (s:=s))
  obtain ⟨_, _, _, b⟩ := (pot_lat (c:=fun _ => 0) (p:=p) (n:=n) (I:=I) (t:=t) (s:=s))
  exact ⟨_, _, a.trans h.hot, h.cold.trans b⟩

lemma sweep (h : Cage t s U) (k : Cage t r V)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (l : t.hi s ≤ t.lo r) :
    V ≤ U ∧ shift ((r - s) * n * logP p) U ≤ V := by
  have edge (c d) (j : Fin n) := t.through n hs hr l (x:=(j:ℕ))
    ⟨by positivity, Nat.cast_le.mpr j.isLt.le⟩ c d
  constructor
  · refine k.cold.trans ((blocks_mono (fun _ => stair.anti fun j =>
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (edge 2 0 j).1)
        (logP_pos p).le)).trans h.hot)
  · refine (shift_mono h.cold).trans (le_trans ?_ k.hot)
    rw [pot, pot, diagonal.uniform, diagonal.uniform, shift_le_iff]
    intro q hq
    rw [stair.qshift_stair]
    apply stair.anti
    intro j
    apply sub_le_iff_le_add.mp
    rw [←sub_mul]
    exact (mul_le_mul_of_nonneg_right (edge 0 2 j).2 (logP_pos p).le).trans hq

end Cage

section Frob

variable [PeriodAPI]

variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]

def kiln (a : ℤ) : DRaw p D ≃o DRaw p D where
  toFun := frobRaw a
  invFun := frobRaw (-a)
  left_inv x := by rw [←frobRaw_add, neg_add_cancel, frobRaw_zero]
  right_inv x := by rw [←frobRaw_add, add_neg_cancel, frobRaw_zero]
  map_rel_iff' := frobRaw_le _

lemma frob_sup {A : Type} (a : ℤ) (f : A → DRaw p D) :
    frobRaw a (⨆ i, f i) = ⨆ i, frobRaw a (f i) := (kiln a).map_iSup f

lemma frob_pot (a : ℤ) :
    frobRaw a (pot p n t c s) = pot p n t c (p ^ a * s) := by
  unfold pot diagonal blocks dPi
  rw [frob_sup]
  refine iSup_congr fun i => ?_
  rw [←map_frobRaw]
  simp only [stair.cyclic, stair, frob_sup]
  refine congrArg (Submodule.map _) (iSup_congr fun j => ?_)
  rw [tread, tread, ←map_frobRaw, bar, bar, frobRaw_shift, frobRaw_std, ←mul_assoc, ←mul_assoc]

lemma Cage.frob (h : Cage t s U) (a : ℤ) :
    Cage t (p ^ a * s) (frobRaw a U) :=
  ⟨by rw [←frob_pot, frobRaw_le]; exact h.hot,
   by rw [←frob_pot, frobRaw_le]; exact h.cold⟩

end Frob

namespace Swap

lemma all [API] (u : IsLat U) (v : IsLat V) (w : Swap t c s r U V J)
    (x : ℝ) (hx : 0 < x) :
    boxGap p (shift x U) V ≤
      boxGap p (shift x (pot p n t c s)) (pot p n t c r) + J * logP p := by
  suffices x ≤ 0 ∨ boxGap p (shift x U) V ≤
      boxGap p (shift x (pot p n t c s)) (pot p n t c r) + J * logP p from
    this.resolve_left (not_le.mpr hx)
  clear hx
  revert x
  refine stair.depth_induction p ?_ ?_
  · exact isClosed_Iic.union (isClosed_le ((fiber p _).continuous_gap_delta u v)
      (((fiber p _).continuous_gap_delta pot_lat pot_lat).add continuous_const))
  · intro q
    rw [shift_q, shift_q]
    rcases lt_or_ge 0 q with h | h
    · exact .inr (w q h)
    · exact .inl (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (logP_pos p).le)

lemma frob [PeriodAPI] (u : IsLat U) (v : IsLat V) (w : Swap t c s r U V J)
    (a : ℤ) :
    Swap t c (p ^ a * s) (p ^ a * r) (frobRaw a U) (frobRaw a V) (p ^ a * J) := by
  intro q hq
  have pp : 0 < (p:ℝ) ^ a := zpow_pos (by exact_mod_cast (Fact.out:p.Prime).pos) _
  let x := q * logP p / (p:ℝ) ^ a
  have hx : 0 < x := by unfold x; have := logP_pos p; positivity
  rw [←frob_pot, ←frob_pot, ←shift_q, ←shift_q, show (q:ℝ) * logP p = p ^ a * x from
    (mul_div_cancel₀ _ pp.ne').symm,
    ←frobRaw_shift, ←frobRaw_shift, gap_frobRaw _ (u.shift _) v,
    gap_frobRaw _ (pot_lat.shift _) pot_lat, mul_assoc ((p:ℝ) ^ a), ←mul_add]
  exact mul_le_mul_of_nonneg_left (w.all u v x hx) pp.le

variable [API]

def pair (U V : Vessel p n I) (x) := boxGap p (shift x U) V + boxGap p (shift x V) U

lemma gap_zero (u : IsLat U) (v : IsLat V) (h : U ≤ V) : boxGap p U V = 0 :=
  (fiber p _).gap_of_le u v h

lemma integ (u : IsLat U) (v : IsLat V) : IntegrableOn (pair U V) (Set.Ioi 0) :=
  ((fiber p _).integrableOn_gap_delta u v _).add ((fiber p _).integrableOn_gap_delta v u _)

lemma estimate (hs : 0 ≤ s) (hr : 0 ≤ r) (l : t.hi s ≤ t.lo r)
    (u : Cage t s U) (v : Cage t r V) (w : Swap t c s r U V J) :
    (fiber p _).dSq U V - (fiber p _).dSq (pot p n t c s) (pot p n t c r) ≤
      2 * ((r - s) * n * logP p) * (J * logP p) := by
  have sr : s ≤ r := by
    unfold Apron.lo Apron.hi at l
    nlinarith [t.pos]
  let a := (r - s) * n * logP p
  have ap : 0 ≤ a := by unfold a; have := logP_pos p; positivity
  let F := (Set.Ioc 0 a).indicator (fun _ => J * logP p)
  let U' := pot p n t c s
  let V' := pot p n t c r
  have ul := u.lat
  have vl := v.lat
  have up : IsLat U' := pot_lat
  have vp : IsLat V' := pot_lat
  obtain ⟨b, cross⟩ := u.sweep v hs hr l
  have h (x : ℝ) (hx : 0 < x) : pair U V x - pair U' V' x ≤ F x := by
    rw [pair, pair, gap_zero (vl.shift _) ul ((shift_le hx.le).trans b), add_zero]
    have n1 : 0 ≤ boxGap p (shift x U') V' := (fiber p _).gap_nonneg (up.shift _) vp
    have n2 : 0 ≤ boxGap p (shift x V') U' := (fiber p _).gap_nonneg (vp.shift _) up
    unfold F
    rcases le_or_gt x a with k | k
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 a from ⟨hx, k⟩)]
      unfold U' V' at *
      linarith [w.all ul vl x hx]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc 0 a from fun h => k.not_ge h.2),
        gap_zero (ul.shift _) vl ((shift_anti k.le).trans cross)]
      linarith
  have fi : Integrable F :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  change 2 * (∫ x in Set.Ioi 0, pair U V x) - 2 * (∫ x in Set.Ioi 0, pair U' V' x) ≤ _
  rw [←mul_sub, ←integral_sub (integ ul vl) (integ up vp), mul_assoc 2 a]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (setIntegral_mono_on ((integ ul vl).sub (integ up vp)) fi.integrableOn measurableSet_Ioi h).trans_eq ?_
  unfold F
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
    Set.Ioc_subset_Ioi_self, setIntegral_const, Real.volume_real_Ioc_of_le ap, sub_zero, smul_eq_mul]

end Swap

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio
