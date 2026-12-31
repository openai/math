module

public import OAI.NumberTheory.Langlands.ColorMark
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.ColorPrice
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Prism.PrismProof

/-!
# The reduction to colors and mixed targets
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Colors.Echo

open Axes
open Filter Topology CategoryTheory
open FundamentalCurve Forms Pairing
open scoped RealInnerProductSpace

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} {X : Axes K n} {C : X.Colors}

variable [Points k] {m : Metering K} (e : C.Echo m)

abbrev prism : X.Prism where
  fee := C.fee
  mark := e.mark

variable [Points.HeightAPI k] (c : C.Valid) (h : X.Law) (v : m.Valid)
include c h v

theorem good (im : m.Imprints) : e.prism.Good m where
  total := c.fee_total h
  comp := c.fee_comp
  le := e.le
  approx := im
  here hf x v' := by
    have u := Axes.includes v.toValid hf
    unfold Prism.gap
    change (C.fee _ _).q _ + _ - 2 * ⟪e.mark _ _ _,_⟫ = _
    rw [c.q_includes v h u, ite_eq_left rfl, e.includes u]
    exact (v.inner_scheme _ x v').symm
  there hf x _ hne := by
    rw [show e.prism.fee = C.fee from rfl,
      c.q_includes v h (Axes.includes v.toValid hf), ite_eq_right hne]

variable {b : X.Actor}

lemma gap_near {i j} {x y} {u w : K.H} {δ} (hne : i ≠ j)
    (hx : Near m b i x u δ) (hy : Near m b j y w δ) :
    e.prism.gap b i (x+y) u ≤ δ := by
  have qy : (C.fee b i).q y = 0 := by
    obtain ⟨_,_,_,_,hfy,rfl,_⟩ := hy
    rw [c.q_includes v h hfy, ite_eq_right hne]
  have ey : (C.fee b i).q.of y = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, RatPSD.norm_of, RatPSD.norm_sq,qy]
  have q : (C.fee b i).q (x+y) = (C.fee b i).q x := by
    simp only [← RatPSD.norm_sq, ← RatPSD.norm_of, map_add, ey, add_zero]
  have my : e.mark b i y = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    exact le_antisymm ((e.le b i y).trans_eq qy) (sq_nonneg _)
  change (C.fee _ _).q _ + _ - 2 * ⟪e.mark _ _ _,_⟫ ≤ _
  rw [q,map_add,my,add_zero]
  obtain ⟨_,_,_,_,hfx,rfl,hδ⟩ := hx
  rw [c.q_includes v h hfx, ite_eq_left rfl, e.includes hfx]
  exact hδ

lemma mix (hm : C.Mixed m) : e.prism.Mix := by
  intro a p d z B hB dial u w hu hw ε he
  let t : Trial K n := ⟨p,d,z,B,hB,dial,u,w,hu,hw⟩
  obtain ⟨b,x,ab,hx,ex⟩ := hm t a (half_pos (sq_pos_of_pos he)) he
  refine ⟨b,x,ab,fun σ r => ?_,fun D hD => ?_⟩
  · obtain ⟨y,w,g,hy,hw⟩ := hx σ r
    rw [Finset.sum_pair p.lt.ne,g]
    nth_rw 2 [add_comm y w]
    exact (add_le_add (e.gap_near c h v p.lt.ne hy hw)
      (e.gap_near c h v p.lt.ne' hw hy)).trans_eq (add_halves _)
  · rw [Prism.part, Finset.sum_pair p.lt.ne, Trop.Price.add_apply]
    exact ex D hD

include e
public theorem reduction (im : m.Imprints) : C.Reduction m :=
  fun hm => (e.good c h v im).sharp (e.mix c h v hm)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Colors.Echo
