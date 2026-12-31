module

public import OAI.NumberTheory.Langlands.LMS.Stage.Slice
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# World law on a plot

A closed convex sublevel of height at the generic site,
containing all anchors, also contains glides through its points;
thus temperature invariance. Otherwise we inherit desired properties
directly by isometry of the plot (including exact J-costs).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}

namespace Anchor

theorem h_D (a : S.Anchor K) (A t) : S.ht.h (a.D A t) = 0 := by
  rw [Height.h, a.d, neg_zero]

variable [JTheory.{0}] [HaveHeight.{0,0}]

theorem h_glide_le (a : S.Anchor K) (x : S.G (a.reg.row A)) (t) :
    S.ht.h (a.glide .gen x t) ≤ S.ht.h x := by
  by_contra! hx
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hx
  have closed : IsClosed {x : S.G (a.reg.row A) | S.ht.h x ≤ ↑b} :=
    (S.h_lsc _).isClosed_preimage b
  apply not_le.mpr hb'
  refine a.glide_mem .gen closed ?_ ?_ hb.le t
  · intro y hy z hz s hs hs'
    change S.ht.h _ ≤ _
    convert (S.goodHeight _).goodCost.convex (a := b) hy (b := b) hz hs hs' using 2
    ring
  · intro u
    change S.ht.h (a.D A u) ≤ _
    rw [a.h_D]
    exact (S.h_nonneg x).trans hb.le

theorem Parallel.h_glide {a : S.Anchor K} {x : S.G (a.reg.row A)}
    (hx : a.Parallel .gen x) (t) :
    S.ht.h (a.glide .gen x t) = S.ht.h x := by
  refine le_antisymm (a.h_glide_le x t) ?_
  simpa only [a.glide_cancel _ _ hx] using a.h_glide_le (a.glide .gen x t) (-t)

end Anchor

namespace Plot

open Langlands

variable {a : S.Anchor K} {R : Slice a} (M : Plot R)

theorem cone : IsCone M.W.gen where
  cone A := (M.isometry .gen A).catCone_of_dilate (M.map_zero ..)
    fun x t _ => (M.mem_range _).mpr
      ⟨R.dilate t (M.keep .gen x), (M.parallel .gen x).dilate t⟩

theorem map_dilate (x : State M.W.gen A) (t) :
    M.map .gen (dilate t x) = dilate t (M.map .gen x) := by
  let := M.cone
  exact (M.isometry .gen A).dilate (M.map_zero ..) t x

theorem J_map (p) (x : State M.W.gen A) (y : State (M.W.geo p) A) :
    S.J p (M.map .gen x) (M.map p y) = (M.W.sunAt p).J x y := by
  let := M.cone
  have h (q) (u v : State (M.W.geo q) A) :
      dist (M.map q u) (M.map q v) ^ 2 = 1 * dist u v ^ 2 := by
    rw [M.dist_map, one_mul]
  rw [← one_mul ((M.W.sunAt p).J ..)]
  exact SunMap.J_of_dist_sq ((M.W.sunAt p).atLab A) (S.sunFamily _ p)
    (M.map .gen) (M.map p) 1 (M.map_zero ..) (h .gen) (h p)
    (fun u => (M.map_sunAt p u).symm) x y

theorem cost_map (r : RefSpec V) (z : M.W.Refs r A) (x : State M.W.gen A) :
    S.cost r (fun i => M.map _ (z i)) (M.map .gen x) = M.W.cost r z x := by
  rw [S.cost_eq, M.h_map]
  simp_rw [M.J_map]
  rfl

variable [JTheory.{0}] [HaveHeight.{0,0}]

theorem law (he : S.ht.Exact) : WorldLaw M.W where
  cone := M.cone
  wt_nonneg v := by rw [M.wt]; exact (S.pos v).le
  height_nonneg x := by rw [← M.h_map]; exact S.h_nonneg _
  height_zero _ := by rw [← M.h_map, M.map_zero, S.h_zero]
  height_lsc A := by
    simp_rw [← M.h_map]
    exact (S.h_lsc _).comp (M.isometry .gen A).continuous
  height_hom x _ hc := by
    rw [← M.h_map, M.map_dilate, S.h_dilate _ hc.le, M.h_map]
  height_push e x := by
    rw [← M.h_map, ← M.h_map, M.map_push, Height.h, S.ht.d_act, Height.h]
  height_tens x y := by
    simp_rw [← M.h_map, Height.h]
    rw [M.map_tens, regMul, S.ht.d_act, he.d_mul,
      S.neutral.top_zero, S.neutral.top_zero,
      mul_zero, mul_zero, add_zero, EReal.coe_zero, add_zero]
    exact EReal.neg_add (.inr (S.ht.ne_top _)) (.inl (S.ht.ne_top _))
  height_warm x t := by
    rw [← M.h_map, M.map_warm, (M.parallel .gen x).h_glide, M.h_map]
  convex A := by
    intro s z
    let u (v : V) := M.map (.loc v) (z v)
    have heq (x : State M.W.gen A) :
        baseCost M.W.wt M.W.height (fun v => (M.W.sun v).atLab A) s z x =
        baseCost n S.ht.h (fun v => S.sunFamily _ (.loc v)) s u (M.map .gen x) := by
      rw [M.wt]
      change _ = S.ht.h (M.map .gen x) -
        ↑(∑ v ∈ s, n v * S.J (.loc v) (M.map .gen x) (M.map (.loc v) (z v)))
      simp_rw [M.h_map, M.J_map]
      rfl
    intro x b hx y c hy t ht ht'
    rw [heq] at hx hy ⊢
    rw [(M.isometry .gen A).interp]
    exact (S.goodHeight _).convex s u hx hy ht ht'

end Plot
end OAI.NumberTheory.Langlands.LMS.Stage
