module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Reel

/-!
# Billing a radial law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


lemma repeated_cover {α : Type*} [Lattice α] [Ranked α] [Lowers α]
    {x y : α} {δ : ℝ} (hδ : 0 < δ) (h : x ≤ y ⊔ lower δ x) {w : ℝ} (hw : 0 ≤ w) :
    x ≤ y ⊔ lower w x := by
  have aux (n : ℕ) : x ≤ y ⊔ lower (δ * n) x := by
    induction n with
    | zero => simp [lower_zero]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm, lower_add hδ.le (by positivity)]
      refine h.trans (sup_le le_sup_left ((lower_mono δ ih).trans ?_))
      rw [lower_sup]
      exact sup_le_sup (lower_le ..) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (w / δ)
  have he := (div_lt_iff₀' hδ).mp hn
  refine (aux n).trans (sup_le_sup le_rfl ?_)
  rw [← sub_add_cancel (δ * n) w, lower_add (sub_nonneg.mpr he.le) hw]
  exact lower_le ..

open Snapshot
variable {C : Ac} [Abel C] [EMeasured C] {X Y : C}
  {a : Shutter X} {b : Shutter Y} {d : ℕ}

lemma mono_push (f : Mor X Y) : Monotone (push (a := a) b f) :=
  fun _ _ h => f.push_mono h

lemma sup_push (f : Mor X Y) (x y : Snapshot a) :
    push b f (x ⊔ y) = push b f x ⊔ push b f y :=
  Snapshot.ext (f.push_sup ..)

namespace Reel
variable [ELengthComplete C] (r : Reel a d) (f : Mor X Y)
  {w : ℝ} (hw : 0 < w) {top : Snapshot b}

include hw

lemma pay (h : ∃ᶠ t in 𝓝[>] (0:ℝ), push b f (r.showAt t w) ≤ top) {p} (hp : 0 ≤ p) :
    push b f ((r.law.jet p).win w) ≤ top := by
  let j := r.law.jet p
  refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  have lim : Tendsto (fun t => t*p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul, id_eq] using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const p)
  have lim' : Tendsto (fun t => (t*p) * j.rate) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using lim.mul_const j.rate
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds lim'
  refine (((h.and_eventually self_mem_nhdsWithin).and_eventually
    (lim.eventually (gt_mem_nhds hw)))) |>.mono ?_
  rintro t ⟨⟨h, ht⟩, ht'⟩
  have ht0 : 0 < t := ht
  have hd := sub_nonneg.mpr ht'.le
  have hle : push b f (j.win (w-t*p)) ≤ top :=
    (mono_push f (r.law.above ht0 hp hd)).trans (by simpa using h)
  refine (gap_anti_right hle _).trans ((gap_push_le ..).trans ?_)
  change gap (j.win _) _ ≤ _
  rw [gap_eq, sup_eq_left.mpr (j.mono (sub_le_self _ (mul_nonneg ht0.le hp))),
    j.length hw.le, j.length hd]
  exact le_of_eq (by ring)

variable (prices : ∀ x : Snapshot a, ∀ h, push b f (lower h x) = lower h (push b f x))
  (h : ∃ᶠ t in 𝓝[>] (0:ℝ), push b f (r.showAt t w) ≤ top)
  {dust : Snapshot b} {q H : ℝ} (hH : 0 ≤ H)
include prices h hH

private lemma recover_once {t p u} (ht : 0 < t) (hp : 0 ≤ p) (hu : p < u)
    (hδ : t * (u-p) < w)
    (hd : top ≤ dust ⊔ push b f (r.showAt t (w+t*p))) :
    top ≤ dust ⊔ lower H top ⊔ push b f (r.flag.cut u (w+t*p)) := by
  let δ := t * (u-p)
  have hδ' : 0 < δ := mul_pos ht (sub_pos.mpr hu)
  have hwδ := sub_nonneg.mpr hδ.le
  let B := (w+t*p)/t
  have hb : t*B = w+t*p := mul_div_cancel₀ _ ht.ne'
  have hs : t*u + (w-δ) = w+t*p := by dsimp [δ]; ring
  have hB : 0 ≤ B := by unfold B; positivity
  rw [sup_right_comm]
  refine repeated_cover hδ' (hd.trans (sup_le (le_sup_left.trans le_sup_left) ?_)) hH
  have hj := r.law.replace ht (hp.trans hu.le) hwδ (hs.trans hb.symm).le
  rw [hs] at hj
  refine (mono_push f hj).trans ?_
  rw [sup_push]
  refine sup_le_sup ((mono_push f (r.law.win_mono (le_flange d u) le_rfl)).trans
    le_sup_right) ?_
  erw [← (r.law.jet B).lowers hδ'.le hwδ, sub_add_cancel, prices]
  exact lower_mono _ (r.pay f hw h hB)

lemma recover (hq : 0 ≤ q)
    (detect : ∀ p, q < p → ∃ᶠ t in 𝓝[>] (0:ℝ),
      top ≤ dust ⊔ push b f (r.showAt t (w+t*p))) :
    top ≤ dust ⊔ lower H top ⊔ push b f (r.flag.cut q w) := by
  refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  let price (v u : ℝ) := v * (r.density * (u ^ d / d.factorial))
  have lim : Tendsto (fun u => price w u - price w q) (𝓝[>] q) (𝓝 0) := by
    have h' : Continuous (fun u => price w u - price w q) := by unfold price; fun_prop
    simpa using (h'.continuousWithinAt (s := Ioi q) (x := q)).tendsto
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim

  filter_upwards [self_mem_nhdsWithin] with u (hu : q < u)
  obtain ⟨p, hp, hpu⟩ := exists_between hu
  have hp0 := hq.trans hp.le
  have lim' : Tendsto (fun t => price (w+t*p) u - price w q) (𝓝[>] (0:ℝ))
      (𝓝 (price w u - price w q)) := by
    have h' : Continuous (fun t => price (w+t*p) u - price w q) := by unfold price; fun_prop
    simpa using (h'.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds lim'
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t * (u-p) < w :=
    ((continuous_id.mul continuous_const).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa using hw))
  refine (((detect p hp).and_eventually self_mem_nhdsWithin).and_eventually small).mono ?_
  rintro t ⟨⟨hd, (ht : 0 < t)⟩, hsmall⟩
  refine (gap_mono_left (r.recover_once f hw prices h hH ht hp0 hpu hsmall hd) _).trans ?_

  refine ((le_add_of_nonneg_right (gap_nonneg ..)).trans
    (gap_sup_add_gap_inf ..)).trans ?_
  rw [gap_self, zero_add]
  refine (gap_push_le ..).trans ?_
  have hw' := le_add_of_nonneg_right (a := w) (mul_nonneg ht.le hp0)
  rw [gap_eq, sup_eq_left.mpr (r.flag.mono_cut hu.le hw'),
    r.length (hq.trans hu.le) (hw.le.trans hw'), r.length hq hw.le]

end Reel

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
