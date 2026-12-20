/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Cruise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

omit [PlaceAPI] in
lemma Body.Finite.st_nd {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {P : Board G}
    {b : Body P X} {k : P.K} (h : b.Finite k) :
    HasSt ((b.run k).nd b.base) (Real.sqrt (b.pace k)) := by
  let d := (b.run k).nd b.base
  have s : HasSt (d^2) _ := h.st
  have l := has_sts (show d ≼ 1 by trop)
  have nd : 0 ≤ sts d := (HasSt.zero.le l).mpr (by unfold d; trop)
  rwa [← (l.pow 2).unique s,Real.sqrt_sq nd]


open Filter
open scoped Topology

namespace Stage.Cruise

variable {S : Stage F ξ ε r} {C : ℝ} (q : S.Cruise C)
  {x : ℝˢ} (l : x ≼ 1) (i : ℤ) {h w : ℝˢ}

include q

lemma wobble (W : Size w ε) (H : Size h ε) (j : ℤ) :
    dist (Real.sqrt ((S.rect W H).pace (Token.tap j x l)))
        (Real.sqrt ((S.rect W H).pace (Token.tap i x l))) ≤
      Pas.Roll.wobble (r.θ z) (4*C) (sts x) (-i) (-j) := by
  let b := S.rect W H
  let v := Pas.Roll.wobble (r.θ z) (4*C) (sts x) (-i) (-j)
  have m : (b.run (Token.tap j x l)).nd (b.run (Token.tap i x l)) ≤ₐ[2]
      z.main.G.ofReal v :=
    (q.beats W H).wobble j i (i := 2) (j := 2) (by decide) (by decide) (has_sts l) (has_sts l)
  rw [Real.dist_eq]
  apply ((((q.rect_fin l j W H).st_nd.sub (q.rect_fin l i W H).st_nd).abs).le
    (show HasSt (z.main.G.ofReal v) v by trop)).mpr
  exact (AlmostLE.of_le (Arena.Pt.abs_d_sub ..)).trans m


lemma wobble_limit (H : Size h ε) {w : ℤ → ℝˢ} (W : ∀ j, Size (w j) ε)
    (lim : Tendsto (fun j => span ε (w j)) (Pas.Roll.returns (r.θ z) (-i)) (𝓝 0)) :
    Tendsto (fun j => (S.rect (W j) H).pace (Token.tap (-j) x l))
      (Pas.Roll.returns (r.θ z) (-i)) (𝓝 (q.width l i H).floor) := by
  let P := q.width l i H
  have a := P.limit_small W lim
  have nn := ge_of_tendsto a (.of_forall fun j => P.nn (W j))
  have b : Tendsto (fun j => Real.sqrt ((S.rect (W j) H).pace (Token.tap (-j) x l)))
      (Pas.Roll.returns (r.θ z) (-i)) (𝓝 (Real.sqrt P.floor)) := by
    apply a.sqrt.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (Pas.Roll.tendsto_wobble _ (4*C) (sts x) _)
    intro j
    rw [dist_comm]
    simpa only [neg_neg] using! q.wobble l i (W j) H (-j)
  have c := b.pow 2
  rw [Real.sq_sqrt nn] at c
  exact c.congr (fun j => Real.sq_sqrt (q.rect_fin l (-j) (W j) H).nn)
