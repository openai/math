module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.MW.Palette.Blur

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace MW.Palette

open Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S}
  {z : Ink} {x : C.Loop} {X : S.V.Flag} {n : ℕˢ}

theorem dim_ready {c} (q : R.Cap c) (b : X.box c) (h : R.Ready x X) :
    Dim R X x where
  rest := Cabinet.rest S q.1 (by trop only [q.2,R.below]) b (by rtrop only [h.height])
  dim i := by
    have d : R.p * C.fee S.s X (C.basic x i) ≼ₐ[R.B] 1 := h.pulse i
    trop -triggers only [d,R.high]

theorem Dim.loop_nsmul (h : Dim R X x)
    (m : R.b.Mod n) (a : R.Mark z) (an : R.Mark (n • z)) :
    Blur R X (C.lamp (n • x) z) (C.lamp x (n • z)) := by
  refine ⟨a.works _, an.works _, ?_⟩
  let p : Card C.E := ★[f := dye C.E z](fun u => f (n • u))
  have r : Ratio (n^2*1) (n • z) p := by
    convert a.main.ratio.pull n using 1
    unfold p; standardize; rfl
  have e : C.draw x p = C.lamp (n • x) z := by
    unfold p; standardize; rfl
  let k := n^2*1+1
  have d : n^2*1+1 ≤ 2*k := by standardize; exact Nat.le_mul_of_pos_left _ (by decide)
  have mk : R.b.Mod k := by
    have t : (k:ℝˢ) = (n:ℝˢ)^2*1+1 := by unfold k; standardize; norm_cast
    trop only [m,t]
  have v := h.rest.compare (x:=x) r an.main.ratio d
    (by trop only [mk,R.below]) (by rw [e]; exact a.quiet _) (an.quiet x)
  rw [e, ←lamp] at v
  have b : 0 ≤ (((C.play S.s (C.lamp (n • x) z)).move X).d₁
      ((C.play S.s (C.lamp x (n • z))).move X)) / S.V.dim :=
    div_nonneg (HX.Obj.Flag.d₁_nonneg ..) S.dim_pos.le
  unfold Fog
  rtrop only [v,b,mk,h.dim false,h.dim true]

end MW.Palette
end OAI.NumberTheory.RankCircuits
