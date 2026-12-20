module

public import OAI.NumberTheory.RankCircuits.Aero.Heat
import OAI.Algebra.Order.MultiplicationBounds

/-! # Weighted requests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S) (σ : Arch K) (M : Mesh) {z : Sensor K α}

/-- Crossing a block in one step. -/
lemma cross {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S.Site X} {N : Layout S.Site Y} {f : X → α → ℂ} {g : Y → α → ℂ} {c : ℝ}
    (h : Y ↪ X) (hl : N.Local L h)
    (u : Y → ℂ) (hp : (L.prod N).Pure (fun p => u p.2)) (hn : ∀ y, ‖u y‖ ≤ 1)
    (hg : ∀ y x, glow (c * i.t) * g y x = u y * f (h y) x) :
    post (mk i) N g + coin c ≤ post (mk i) L f := by
  have e : (mk i).q.val (.subsingle S.Site Unit) (fun _ => glow (c*i.t)) = c := by
    rw [QPrice.val_const,log_glow,mul_div_cancel_right₀ _ (pos i).ne']
  calc
    _ = post (mk i) N (fun y x => glow (c*i.t) * g y x) := by
      rw [add_comm, ← post_eq_coin _ e, post_add]
      exact post_eq (Equiv.punitProd _) (fun _ _ _ h => h.2) (fun _ => rfl)
    _ ≤ _ := ?_
  let := Fintype.ofFinite X
  refine post_forward _ ((Layout.pure_eq (L.local_fst N) (hl.comp (L.local_snd N))).mul hp) ?_ ?_ ?_
  · intro p
    split
    · rw [one_mul]; exact hn _
    · simp
  · simp
    grind
  · intro y
    ext; simp [hg,ite_smul,ite_apply]

def weightCell (x : ℂ) (b : Band) (s : ℝ) (j k : ℕ) :=
  cell x j k * glow (-s * (b.a*j + b.b*k))

lemma prod_weightCell (x : Fin n → ℂ) (b : Band) (s : ℝ) (j k : Fin n → ℕ) :
    ∏ l, weightCell (x l) b s (j l) (k l) =
      brick x j k * glow (-s * (b.a*weight j + b.b*weight k)) := by
  simp only [brick,weightCell,glow,weight,Finset.prod_mul_distrib,
    ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]


def dart (z : Sensor K α) (r : ℝ) :=
  beam (mk i) (S.core z.plus) (S.core z.minus) (fun x (j k : Seat r i.t) =>
    weightCell (σ (z.read x)) z.band z.size j.val k.val)


def ward {m : ℝ} (s : ℝ) (j : Batch n m) :=
  glow (s * (weight j.val - m))

lemma ward_bound {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (j : Batch n m) :
    ‖ward s j‖ ≤ 1 := by
  rw [ward, norm_glow,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (batch_le j hm))

lemma packet_dart (hz : 0 ≤ z.size) {o : Pick n} {r : ℝ}
    (hp : cutP (M.step z) o ≤ r) (hm : cutM (M.step z) o ≤ r) :
    Pay (packet (mk i) σ M i.t z o) (-(units o * ideal i.t z))
      (repeatBy (Fin n) (dart i σ z r)) := by
  have ht := (pos i).le
  have a := mul_nonneg (cutP_nn (M.step_pos z).le o) ht
  have b := mul_nonneg (cutM_nn (M.step_pos z).le o) ht
  rw [Pay, ← coin_move,packet,wave,add_assoc,← map_add,debit_eq,neg_add_rev,add_assoc,neg_add_cancel, add_zero]
  simp only [dart,beam,repeatBy_apply,pre_post,post_sum]
  refine cross i (((readBatch ((max_eq_right a).le.trans (mul_le_mul_of_nonneg_right hp ht))).prodMap
      (readBatch ((max_eq_right b).le.trans (mul_le_mul_of_nonneg_right hm ht)))).trans
        (Equiv.arrowProdEquivProdArrow ..).symm.toEmbedding)
    ?_ (fun y => ward (z.size*z.band.a) y.1 * ward (z.size*z.band.b) y.2) ?_ ?_ ?_
  · intro _ _ _ h l
    exact ⟨fun e => by simp; rw [h.1 e],fun e => by simp; rw [h.2 e]⟩
  · exact Layout.Pure.mul (Layout.At.pure (fun _ _ h => by rw [h.2.1 rfl]))
      (Layout.At.pure (fun _ _ h => by rw [h.2.2 rfl]))
  · intro y
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (ward_bound a (mul_nonneg hz z.band.pos.le) _) (norm_nonneg _)
      (ward_bound b (mul_nonneg hz z.band.pos'.le) _)
  · intro y x
    rw [Finset.prod_apply]
    let f := (fun a => σ (z.read a)) ∘ x
    change _ * brick f _ _ = _ * ∏ l, weightCell (f l) z.band z.size (y.1.val l) (y.2.val l)
    rw [prod_weightCell,ward,ward,glow_mul,mul_comm,mul_left_comm (glow _) (brick ..),glow_mul]
    congr 2
    unfold tick
    ring


def rebate (t : ℝ) (z : Sensor K α) (r : ℝ) :=
  if r = 0 then (0:ℝ) else ideal t z

def load (z : Sensor K α) (r : ℝ) :=
  dart i σ z r + coin (-rebate i.t z r)

def radius (M : Mesh) (z : Sensor K α) (o : Pick n) :=
  M.step z * units o

lemma radius_nn (z : Sensor K α) (o : Pick n) : 0 ≤ radius M z o := by
  exact mul_nonneg (M.step_pos z).le (by cases o <;> simp [units])


lemma packet_load (hz : 0 ≤ z.size) (hn : 0 < n) (o : Pick n) :
    packet (mk i) σ M i.t z o ≤ repeatBy (Fin n) (load i σ z (radius M z o)) := by
  have h := M.step_pos z
  rw [load,map_add,repeatBy_coin,Fintype.card_fin]
  refine (packet_dart i σ M hz ?_ ?_).budget ?_
  · cases o
    · simp [radius,units,cutP]
    · exact cutP_le h.le _
  · cases o
    · simp [radius,units,cutM]
    · exact cutM_le h.le _
  · cases o <;> simp [rebate,radius,units,h.ne',hn.ne']
