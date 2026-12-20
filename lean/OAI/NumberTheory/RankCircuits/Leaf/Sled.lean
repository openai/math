/- Changed for OAI.NumberTheory.EllipticRank: removed full Input applications; Console version of matcher. -/
module

public import OAI.NumberTheory.RankCircuits.Leaf.Wall
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Leaf

/-! TV matcher on the complement of an input boundary.
Cf. Ramp.heat_match for the uniform version. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous
open scoped Rack
open Ramp MatTrop
namespace Ice
set_option synthInstance.maxSize 4096
variable {E : EC.Env} {n : ℕˢ} {F G H : Shape}

open scoped Classical in
private theorem warm_match {P A : Type} [Finite P] [Nonempty P] [Finite A] [Nonempty A]
    (C D : P → A → ℝ) (e : Equiv.Perm A) {M r : ℝ} (rp : 0 ≤ r)
    (c : ∀ p, ∃ y, C p y ≤ 0)
    (d : ∀ p, ∃ y, D p y ≤ 0)
    (bad : P → Prop)
    (h : ∀ p y, ¬ bad p → min (C p y) (D p (e y)) ≤ M → |D p (e y)-C p y| ≤ r) :
    TV (fun p => (gibbs (C p)).map e) (fun p => gibbs (D p)) ≤
      (unif P).event bad + (r + Nat.card A * Real.exp (-M)) := by
  rw [← (unif P).avg_const (r+_),Prob.event,← Prob.avg_add]
  apply Prob.avg_mono; intro p
  split
  · exact (Prob.tv_le_one ..).trans (le_add_of_nonneg_right (by positivity))
  rename_i g
  rw [zero_add]
  obtain ⟨_,u⟩ := c p
  obtain ⟨_,v⟩ := d p
  refine (tv_gibbs _ _ _ rp _ _ ?_ ?_).trans
    (add_le_add le_rfl (max_le (gibbs_tail u M) (gibbs_tail v M)))
  · intro y hy; cash [h p y g ((min_le_left ..).trans (le_of_not_ge hy))]
  · intro y hy
    have b := h p (e.symm y) g
    rw [Equiv.apply_symm_apply] at b
    cash [b ((min_le_right ..).trans (le_of_not_ge hy))]

variable {A : Arena topS} {V : A.Obj} [Oven V] (o : Console E V)

theorem near_hot {B : Obj.{0}} [f : HFinite B] [n : Nonempty B]
    (C D : Packet E ⟶ᵢ B ⟶ᵢ ℝˢ)
    (cOK : Tuneful (hot C)) (dOK : Tuneful (hot D))
    (e : HPerm B)
    (c : ∀ p, ∃ y, C p y ≤ 0)
    (d : ∀ p, ∃ y, D p y ≤ 0)
    (bad : IPred (Packet E)) (loss : glacierS.Tiny (event bad))
    (h : ∀ p y, p ∉ bad → ∀ {M}, glacierS.Mod M →
      min (C p y) (D p (e y)) ≤ M → D p (e y) =ₐ[glacierS.v] C p y) :
    (o.leaf (hot C)).Near sampleS (o.leaf (hot D)) := by
  have mb : songS.Mod (info B) := by
    rw [← show HChannel.out (hot C) = B by standardize; rfl]
    exact cOK.gentle
  let M := info B + expU 850
  let r := (expU 850)⁻¹
  have rp : 0 ≤ r := by unfold r; trop
  have m : glacierS.Mod M := by unfold M; trop
  have k (p y) (g : p ∉ bad) (low : min (C p y) (D p (e y)) ≤ M) :
      |D p (e y)-C p y| ≤ r := by unfold r; trop [h p y g m low]
  have w : Pairs (hot C) (hot D) (event bad + (r+hcard B * hexp (-M))) := by
    standardize with f n rp c d k
    exact ⟨e,warm_match C D e rp c d bad k⟩
  have tail : hcard B * hexp (-M) = (hexp (expU 850))⁻¹ := by
    standardize with f n
    rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg,
      Real.exp_log (Nat.cast_pos.mpr Nat.card_pos), ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  have v := o.tv cOK dOK w
  rw [tail] at v
  unfold feeAt r at v
  rtrop [cOK.gentle,bigExp (x:=expU 850) (by trop) (by trop)]

@[internal] def sleigh (F G : Shape) (n : ℕˢ) :
    Packet E ⟶ᵢ Plane E ⟶ᵢ ℝˢ :=
  opack fun p => opack (bill F G n (screen p))

theorem sleigh_val (F G : Shape) (n : ℕˢ) (p : Packet E) (y) :
    sleigh F G n p y = bill F G n (screen p) y := by standardize; rfl

theorem sled_near (f : NSA.Mild glacierS F) (h : NSA.Mild glacierS H)
    (n : ℕˢ)
    (L : Tuneful (hot (sleigh (E:=E) (F*H) H⁻¹ n)))
    (R : Tuneful (HChannel.pull (hot (sleigh (E:=E) F 1 n)) (opack fun p => lift H p))) :
    (o.leaf (hot (sleigh (F*H) H⁻¹ n))).Near sampleS
      (o.leaf (HChannel.pull (hot (sleigh F 1 n)) (opack fun p => lift H p))) := by
  let D := opack fun p : Packet E => sleigh F 1 n (lift H p)
  rw [show HChannel.pull _ _ = hot D by standardize; rfl] at R ⊢
  have t p y : D p y = bill F 1 n (screen (lift H p)) y := by standardize; rfl
  refine near_hot o _ _ L R (scroll H)
    (fun _ => ⟨_, by rw [sleigh_val]; exact (bill_self ..).le⟩)
    (fun _ => ⟨_, by rw [t]; exact (bill_self ..).le⟩)
    (boundary H) (wall_loss E H) ?_
  intro p y b
  rw [sleigh_val,t,screen_lift]
  exact fun m lo => transport f h (safe H b) m lo

end Ice
end OAI.NumberTheory.RankCircuits.Leaf
