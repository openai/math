module

public import OAI.NumberTheory.Langlands.Probe.Orchid
public import OAI.NumberTheory.Langlands.Probe.Angles
public import OAI.NumberTheory.Langlands.Probe.Forecast
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import OAI.NumberTheory.Langlands.Probe.Pure.Cofree
import OAI.NumberTheory.Langlands.Price.Continuation
import Mathlib.Analysis.Convex.PathConnected

/-!
# Pure finite-price characterization

Bridges aims: strengthen the probe pricing foundation to also supply the
literal pure finite-price ingredients (§63). The bulk formalization
instead uses Euler finite prices for efficiency. Here we give a precise
sense of pure price (Calendar), with uniqueness, to compare to. See also
existence and quantitative bridge later.

We work intrinsically in our presentations of probes. The exact rule
for a free line O(−y) on coefficient A is the cost ∑dᵢ(1−arg(yᵢ+zᵢ)/π)
for phase (both lower and upper bounds), and charge factor
∏(−yᵢ−zᵢ)^{dᵢ}/dᵢ!. Just such line rules determine any continuous family.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory Limits DG Filter Topology

section
variable {C D : TriCat.{0}}

/-- Pricing rule (object-wise). -/
structure Pay (P : Price C) (A : C) (Q : Price D) (Y : D) (c : ℝ) (u : ℂ) : Prop where
  low {p} : P.Low p A → Q.Low (p-c) Y
  high {p} : P.High p A → Q.High (p-c) Y
  Z : Q.Z Y = u * P.Z A

end

/-- Category of probes (as TriCat). -/
abbrev D {ι : Type} (d : ι → ℕ) (T : DGCat.{0}) [Stable T] :=
  (cat ℤ d T).triCat

variable {ι : Type} [Fintype ι] (d : ι → ℕ) {T : DGCat.{0}} [Stable T]

def gold (z : ι → ℂ) (y : ι → ℤ) : ℂ :=
  ∏ i, (-(y i : ℂ) - z i) ^ d i / ((d i).factorial : ℂ)

/-- Pure line law at one price. -/
def Day (P : Price T.triCat) (z : ι → ℂ) (Q : Price (D d T)) : Prop :=
  ∀ ⦃y A Y⦄ ⦃η : A ⟶ cell Y y⦄, Orchid η →
    Pay P A Q Y (left d z (realInt y)) (gold d z y)

/-- A continuous pure pricing of finite probes. -/
structure Calendar (P : Price T.triCat) (V : (ι → ℂ) → Price (D d T)) : Prop where
  complete (z) : (V z).Complete
  continuousOn : ContinuousOn V upper
  day {z} : z ∈ upper → Day d P z (V z)

variable {d} {P : Price T.triCat} {Q Q' : Price (D d T)} {z : ι → ℂ} {p : ℝ}

lemma left_mono (hz : z ∈ upper) {x y} (h : x ≤ y) :
    left d z (realInt x) ≤ left d z (realInt y) :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((sub_le_sub_iff_left _).mpr
      (angle_antitone (hz i) (Int.cast_le.mpr (h i)))) (Nat.cast_nonneg _)

/-- Lower vertex of a box ending at f. -/
def sub (d : ι → ℕ) (f : ι → ℤ) : ι → ℤ := fun i => f i - d i

omit [Fintype ι] in
lemma sub_top {f y} (hy : y ∈ box d (sub d f)) : y ≤ f := fun i =>
  (hy i).2.trans (sub_add_cancel ..).le

private lemma low_shift {C : TriCat.{0}} {S : Price C} {X}
    (h : S.Low p X) (n : ℕ) : S.Low (p+n) (C.shift X n) := by
  induction n with
  | zero => simpa [C.shift_zero]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ, ← add_assoc]
    exact (S.low_susp (C.susp_shift ..)).mpr ih

variable [OrchidAPI.{0}]

/-- Untolled box lows recover global low (even through a functor). -/
lemma box_low {C : TriCat.{0}} {S : Price C} {U : D d T ⥤ C}
    (hz : z ∈ upper) (e : TriCat.Exact U)
    (line : ∀ ⦃y A Y⦄ ⦃η : A ⟶ cell Y y⦄, Orchid η →
      ∀ ⦃q⦄, P.Low q A → S.Low (q - left d z (realInt y)) (U.obj Y))
    {X} (f : ι → ℤ)
    (h : ∀ y ∈ box d (sub d f), P.Low p (cell X y)) :
    S.Low (p + right d z (realInt (f+1))) (U.obj X) := by
  refine co_box_peel (sub d f)
    (fun X => (∀ y ∈ box d (sub d f), P.Low p (cell X y)) →
      S.Low (p + right d z (realInt (f+1))) (U.obj X))
    (fun _ z _ => S.low_zero _ (e.isZero z)) ?_ X h
  intro X y hy L i o iso Z t ih h
  refine S.low_ext (t.map e) (ih (fun u hu => ?_))
    (S.low_mono (line o (low_shift (h y hy) (dim d))) ?_)
  · have l : P.Low p (cell L u) :=
      P.low_of_orth fun B hb => cofree_shadow o u (in_bounds hu hy) B
        (fun _ => P.orth hb (P.low_iso (h y hy) iso.some))
    exact P.low_left (t.map (sees_exact u)) (h u hu) l (by linarith)
  · have le : f+1 ≤ loft d y := fun j => add_le_add_left
      (sub_le_iff_le_add.mp (hy j).1) 1
    linarith [left_mono (d := d) hz le,right_add_left d z (realInt (f+1))]

lemma Day.box_low (w : Day d P z Q) (hz : z ∈ upper)
    {X} (f : ι → ℤ)
    (h : ∀ y ∈ box d (sub d f), P.Low p (cell X y)) :
    Q.Low (p + right d z (realInt (f+1))) X :=
  Pure.box_low hz (TriCat.exact_id _) (fun _ _ _ _ o _ => (w o).low) f h

lemma Day.cell_low (w : Day d P z Q) {X} (y : ι → ℤ) (h : Q.Low p X) :
    P.Low (p + left d z (realInt y)) (cell X y) := by
  apply P.low_of_orth
  intro B hb g
  obtain ⟨L,i,o⟩ := (garden d T).some y B
  obtain ⟨f,t⟩ := (o X).2 g
  have l := (w o).high hb
  rw [add_sub_cancel_right] at l
  rw [← t,Q.orth l h f]
  dsimp only
  rw [(sees_exact y).map_zero,comp_zero]

lemma Day.Z_eq (w : Day d P z Q) (w' : Day d P z Q') : Q.Z = Q'.Z := by
  apply funext
  refine box_peel 0 (fun X => Q.Z X = Q'.Z X)
    (fun _ h => by rw [Q.Z_zero h,Q'.Z_zero h]) ?_
  intro X y hy L i o Z t ih
  rw [Q.add t,Q'.add t,(w o).Z,(w' o).Z,ih]

lemma Day.disp (w : Day d P z Q) (w' : Day d P z Q') (hz : z ∈ upper)
    (f : ι → ℤ) :
    Q.Disp Q' (left d z (realInt f) + right d z (realInt (f+1))) := by
  have step {Q Q'} (w : Day d P z Q) (w' : Day d P z Q') (p X)
      (h : Q.Low p X) :
      Q'.Low (p + (left d z (realInt f) + right d z (realInt (f+1)))) X := by
    rw [← add_assoc]
    exact w'.box_low hz f fun y hy => P.low_mono (w.cell_low y h)
      (by gcongr; exact left_mono hz (sub_top hy))
  exact Price.disp_of_low (step w w') (step w' w)

omit [OrchidAPI] [Fintype ι] in
lemma upper_preconnected : IsPreconnected (upper (ι := ι)) := by
  apply Convex.isPreconnected
  intro z hz w hw a b ha hb sum i
  simp only [Pi.add_apply,Pi.smul_apply,Complex.add_im,Complex.real_smul,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  rcases ha.eq_or_lt with rfl|a
  · simpa [show b = 1 by linarith] using hw i
  · exact add_pos_of_pos_of_nonneg (mul_pos a (hz i)) (mul_nonneg hb (hw i).le)

omit [OrchidAPI] in
private lemma pivot (d : ι → ℕ) :
    ∃ z ∈ upper, left d z (realInt 0) + right d z (realInt (0+1)) ≤ 1 := by
  let w : ℝ → ι → ℂ := fun t _ => ((-1/2 : ℝ) : ℂ) + t * Complex.I
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ upper :=
    eventually_mem_nhdsWithin.mono fun t (h : 0 < t) _ => by simpa [w]
  have l (i : ι) : Tendsto (fun t => w t i) (𝓝[>] (0 : ℝ)) (𝓝 ((-1/2 : ℝ) : ℂ)) := by
    rw [show ((-1/2 : ℝ) : ℂ) = w 0 i by simp [w]]
    exact (show Continuous (fun t => w t i) by unfold w; fun_prop).continuousWithinAt
  have hl := left_tendsto d (v := fun _ => -1/2) (x := realInt 0) l e (by intro; norm_num [realInt])
  have hr := right_tendsto d (v := fun _ => -1/2) (x := realInt (0+1)) l (by intro; norm_num [realInt])
  obtain ⟨t,p,q⟩ := (e.and ((hl.add hr).eventually
    (ge_mem_nhds (show (0:ℝ)+0 < 1 by norm_num)))).exists
  exact ⟨_,p,q⟩

theorem Calendar.unique {V W} (h : Calendar d P V) (k : Calendar d P W) :
    Set.EqOn V W upper := by
  have charge z hz := (h.day (z := z) hz).Z_eq (k.day hz)
  obtain ⟨z,hz,p⟩ := pivot d
  exact Price.eq_of_preconnected upper_preconnected h.continuousOn k.continuousOn charge hz
    (((h.day hz).disp (k.day hz) hz 0).eq p (charge z hz))

end OAI.NumberTheory.Langlands.Probe.Pure

/-!
# Many unit axes
Here, a translation of Euler finite prices gives pure prices directly.
-/

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory Limits DG

variable {ι : Type} [Fintype ι]

open Polynomial in
private lemma sep [DecidableEq ι] (k : ι → ℂ) (c : ℂ) :
    Euler.Separate (fun _ => 1) (fun _ => id)
      (fun x => (∏ i, (x i - k i)) * c) := by
  intro i x
  refine ⟨(X - C (k i)) * C ((∏ j ∈ Finset.univ.erase i, (x j - k j)) * c),?_,?_⟩
  · exact (natDegree_mul_C_le ..).trans (natDegree_X_sub_C _).le
  intro t
  simp only [id_eq,eval_mul,eval_sub,eval_X,eval_C]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self,mul_assoc]
  congr 2
  exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

variable {T : DGCat.{0}} [Stable T] [OrchidAPI.{0}]

private lemma unit_zero {y A} {Y : D (fun _ : ι => 1) T} {η : A ⟶ cell Y y}
    (o : Orchid η) (v) (h : ∀ i, y i - 1 ≤ v i ∧ v i ≤ y i) (n : v ≠ y) :
    IsZero (cell Y v) :=
  o.zero (fun i => by have := h i; omega) (fun l => n (l.antisymm (fun i => (h i).2)).symm)

abbrev units (ι : Type) : ι → ℕ := fun _ => 1

lemma units_day {P V r} (h : Forecast (units ι) (tests ℤ (units ι) T) P V r)
    {z : ι → ℂ} (hz : z ∈ upper) :
    Day (units ι) P z (V (z+1)) := by
  have up : z+1 ∈ upper := fun i => by simpa using hz i
  intro y A Y η o
  have := o.iso
  have left_eq : left (units ι) z (realInt y) =
      left (units ι) (z+1) (realInt (y-1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have t := angle_translate (z i) 1 ((y i : ℝ) - 1)
    rw [Complex.ofReal_one, add_comm 1, sub_add_cancel] at t
    simp [realInt,t]
  constructor
  · intro p a
    rw [left_eq, show p - left _ _ _ =
      p - dim (units ι) + right (units ι) (z+1) (realInt (y-1)) by
        linarith [right_add_left (units ι) (z+1) (realInt (y-1))]]
    apply (h.redeem up).low (y-1)
    intro j hj
    change P.Low _ (cell Y _)
    obtain rfl|n := eq_or_ne j 1
    · rw [sub_add_cancel,show toll (1 : ι → ℤ) = dim (units ι) by
        simp [toll,dim,units],sub_add_cancel]
      exact P.low_iso a (asIso η)
    apply P.low_zero _ (unit_zero o _ _ _)
    · intro i
      have := box_zero.mp hj i
      simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]
      unfold units at this; omega
    · intro eq
      exact n (add_left_cancel (eq.trans (sub_add_cancel ..).symm))
  · intro p a
    rw [left_eq]
    apply (V _).high_of_orth
    intro X l f
    have e := h.eval_low up y l
    rw [sub_add_cancel] at e
    exact (o X).1 ((P.orth a e _).trans (P.orth a e _).symm)
  · classical
    let k (i) := (y i : ℂ) - 1
    have grid (v) (b : ∀ i, y i - 1 ≤ v i ∧ v i ≤ y i) :
        P.Z (cell Y v) = (∏ i, ((v i : ℂ) - k i)) * P.Z A := by
      obtain rfl|n := eq_or_ne v y
      · simpa [k] using P.Z_iso (asIso η).symm
      obtain ⟨i,ne⟩ := Function.ne_iff.mp n
      have e : (v i : ℂ) - k i = 0 := sub_eq_zero.mpr (by
        unfold k; exact_mod_cast show v i = y i - 1 by have := b i; omega)
      rw [P.Z_zero (unit_zero o v b n),Finset.prod_eq_zero (Finset.mem_univ i) e,zero_mul]
    have charge := ((h.charge Y).slice (sep k (P.Z A)) (fun i t => y i - t.val)
      (fun i _ _ e => Fin.ext (Int.ofNat_inj.mp
        (sub_right_inj.mp (Int.cast_injective e))))
      (fun j => grid _ (fun i => by
        have : (j i).val < 2 := (j i).isLt
        omega))).2 _ up
    rw [charge,gold]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [k,units]
    ring

end OAI.NumberTheory.Langlands.Probe.Pure
