module

import OAI.NumberTheory.ShaFiniteness.Direct.Contain
public import OAI.NumberTheory.ShaFiniteness.Activation.Iris
public import OAI.NumberTheory.ShaFiniteness.Direct.Metric
public import OAI.NumberTheory.ShaFiniteness.Activation.Fresh

/-!
# Projectors through an Eye

Adding spectator offsets commutes exactly with reduction if the
input already splits over the blocks; hence we can cancel these
offsets after reduction too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory in
lemma Grade.dist_push_sq_of_inf {X Y : Type*} [Flags X] [Flags Y]
    {c : ℝ} {f : Obj X → Obj Y} (p : Grade c f) {x y : X}
    (h : ∀ s t, f (cut x s ⊓ cut y t) = f (cut x s) ⊓ f (cut y t)) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x]
  refine dist_sq_of_displ p.nonneg (displ_scale_of_call p.nonneg fun t => ?_)
  rw [call, call, ← integral_gap_cut, ← integral_gap_cut, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [cut_shift, cut_shift, p.toPush.cut_push, p.toPush.cut_push]
  rw [gap, gap, ← h, p.len_eq, p.len_eq, mul_sub]

namespace Board.Eye

open OAI.NumberTheory.RankCircuits NSA Stage Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp}
variable {P : Board D W s} (e : P.Eye)

lemma trace_inf_range {A : D.Bop} (a : e.Valid A) (p : A * A = A)
    {X} (hx : (P.act A).Stable X) :
    e.trace (X ⊓ (P.act A).range) = e.trace X ⊓ e.trace (P.act A).range := by
  have r : P.act A * P.act A = P.act A := by rw [← P.act_mul a.rat a.rat, p]
  have t : e.see A * e.see A = e.see A := by rw [← e.see_mul a a, p]
  have hy : (e.see A).Stable (e.trace X) := e.map_trace_le a hx
  rw [← Hom.map_eq_inf r hx, ← e.range_projector a p, ← Hom.map_eq_inf t hy]
  exact (e.map_trace_projector a p hx).symm

omit [W.Sound] in
lemma valid_mask (f) : e.Valid (D.lift (Op.mask f)) :=
  Script.valid_mask _

lemma trace_mask (f) :
    e.trace (P.vert (Op.mask f)).range = (e.see (D.lift (Op.mask f))).range :=
  (e.range_projector (e.valid_mask _) (funext fun _ => Op.mask_idem _)).symm

lemma map_trace_mask {T : D.Bop} (h : e.Valid T)
    {p q : IPred D.S}
    (k : ∀ σ, ∃ A, (T σ - A).DivAt D.n (D.emb e.v.2 σ) e.precision ∧
      ∀ x y g, A.coeff x y g ≠ 0 → y ∈ p → x ∈ q) :
    (e.see T).map (e.trace (P.vert (Op.mask p)).range) ≤
      e.trace (P.vert (Op.mask q)).range := by
  have l := e.valid_mask p
  have r := e.valid_mask q
  let V := T * D.lift (Op.mask p)
  let B := D.lift (Op.mask q)
  have eq : e.see V = e.see (B * V) := by
    apply e.see_congr (h.mul l) (r.mul (h.mul l))
    rw [← one_sub_mul]
    intro σ
    obtain ⟨A,d,k⟩ := k σ
    have a := (d.mul_right (l.integral _)).mul_left ((Script.Bop.Valid.one.sub r).integral σ)
    rw [sub_mul, mul_sub] at a
    rw [show (1-B) σ * (A * _) = 0 from by
      change (1 - Op.mask q) * (A * Op.mask p) = 0
      rw [sub_mul, one_mul, Op.mask_mul_eq_of_coeff k, sub_self], sub_zero] at a
    exact a
  rw [e.trace_mask, e.trace_mask, ← Hom.map_top, ← Hom.mul_map, ← e.see_mul h l,
    eq, e.see_mul r (h.mul l), Hom.mul_map]
  exact Hom.map_le_range ..

variable [FlagTheory.{1}]
variable {ι : Type} [Fintype ι] {b : D.S ⟶ᵢ fixed ι} {x y : F P.obj.Cut}
local notation "B" => P.specAction.blocks b

lemma map_iris_flag {T : D.Bop} (h : e.Valid T)
    {a : ι → ℝ} {d : ℝ}
    (k : ∀ σ, ∃ A, (T σ - A).DivAt D.n (D.emb e.v.2 σ) e.precision ∧
      ∀ x y g, A.coeff x y g ≠ 0 → ★(a (b y) ≤ a (b x) + d))
    (t) :
    (e.see T).map (cut (e.iris ((B).flag a)) t) ≤ cut (e.iris ((B).flag a)) (t-d) := by
  rw [e.cut_iris, e.cut_iris, P.specAction.cut_blocks_flag, P.specAction.cut_blocks_flag]
  refine e.map_trace_mask h (fun σ => ?_)
  obtain ⟨A,v,q⟩ := k σ
  refine ⟨A,v, fun x y g hx => ?_⟩
  have i := q x y g hx
  standardize with i
  exact fun hy => sub_le_iff_le_add.mpr (le_trans hy i)

lemma iris_block (hx : (B).Fits x) (z) :
    e.iris (cadd x ((B).flag z)) = cadd (e.iris x) (e.iris ((B).flag z)) := by
  apply e.grade.toPush.push_cadd
  apply e.grade.dist_push_sq_of_inf
  intro s t
  rw [P.specAction.cut_blocks_flag]
  apply e.trace_inf_range (e.valid_mask _) (funext fun _ => Op.mask_idem _)
  let U := {i | t ≤ z i}
  change (P.vert (Op.blocks b U)).Stable (cut x s)
  classical
  rw [← U.coe_toFinset, ← Op.finset_sum_block, P.specAction.sum (fun _ _ => Op.rat_block ..)]
  exact Hom.sum_map_le fun i _ => (P.specAction.blocks_split _ _).mp (hx s) i

private lemma dist_add_le (hx : (B).Fits x) (hy : (B).Fits y) (z) :
    dist (e.iris ((B).add x z)) (e.iris ((B).add y z)) ≤ dist (e.iris x) (e.iris y) := by
  rw [hx.add_eq_cadd, hy.add_eq_cadd, e.iris_block hx, e.iris_block hy]
  exact (dist_cadd_le ..).trans_eq (by rw [dist_self, add_zero])

lemma dist_iris_block (hx : (B).Fits x) (hy : (B).Fits y) (z) :
    dist (e.iris (cadd x ((B).flag z))) (e.iris (cadd y ((B).flag z))) =
      dist (e.iris x) (e.iris y) := by
  rw [← hx.add_eq_cadd, ← hy.add_eq_cadd]
  apply (e.dist_add_le hx hy z).antisymm
  have h := e.dist_add_le ((B).fits_add x z) ((B).fits_add y z) (-z)
  rwa [Blocks.add_add, Blocks.add_add, add_neg_cancel, hx.add_zero, hy.add_zero] at h

end Board.Eye
end OAI.NumberTheory.ShaFiniteness
