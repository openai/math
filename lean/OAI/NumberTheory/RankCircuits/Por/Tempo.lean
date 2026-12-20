/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Chill
public import OAI.NumberTheory.RankCircuits.Por.Lattice
public import OAI.NumberTheory.RankCircuits.Pas.Loft

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

section
open HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {A B U : X.Flag} {q : ℝ}

/-- The tiny-cost test. -/
lemma Cost.tiny (h : Cost A B 0) : A.nd B ≺ 1 := by
  trop only [AlmostEq.trans h.sq (AlmostEq.symm HasSt.zero)]

lemma Cost.change (h : Cost A B q) (k : U.nd A ≺ 1) : Cost U B q := by
  let d := A.nd B
  have s : HasSt (d^2) q := h.sq
  have l : U.nd B =ₐ[2] d := by
    unfold d
    trop only [k,U.unitPt.abs_d_sub A.unitPt B.unitPt]
  have a := has_sts (show d ≼ 1 by trop only [s])
  refine ⟨(Arena.Pt.UI.of_tiny k).trans h.ui,?_⟩
  rw [← (a.pow 2).unique s]
  exact (show HasSt (U.nd B) (sts d) from AlmostEq.trans l a).pow 2

lemma Cost.move (h : Cost A B q) (u : X.Aut) : Cost (u • A) (u • B) q := by
  refine ⟨?_,by rw [Pas.nd_smul]; exact h.sq⟩
  exact (push_gentle u.surjective (by trop)).ui h.ui

end

open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Take
variable (t : Take F ξ ε) (S : Stage F ξ ε r)
  {w h : ℝˢ} (W : Size w ε) (H : Size h ε)

include t
local notation "centerFlag" => Body.base (Stage.rect S W H)
local notation "fire" => Cab.strike F (Stage.Machine.deck (Stage.rectM S W H)) (Stage.unit S)


lemma home (i : ℤ) {x u} (l : HasSt x u) :
    Cost (fire i 2 x • centerFlag) centerFlag (2*u^2) := by
  obtain ⟨a,ha,f,_⟩ := S.fitting W H i
  obtain ⟨_,b⟩ := S.hatch W H ha f
  let k := Token.tap i x l.bdd
  change Cost ((S.rect W H).run k) _ _
  constructor
  · apply b.ui
    rw [← S.dye_wave ha H l.bdd]
    change Arena.Pt.UI _ (S.bar ha H).base.unitPt
    rw [← S.dye_base]
    exact (S.dyed ha H).gentle.ui (t.ui (S.sector ha) l)
  · rw [← (has_sts l.bdd).unique l, ← t.rect_pace S W H i l.bdd]
    exact ((t.cruise S).rect_fin l.bdd i W H).st

lemma any_axis (i : ℤ) {j : Fin 12} (hj : j < 8) {x u} (l : HasSt x u) :
    Cost (fire i j x • centerFlag) centerFlag (2*u^2) := by
  apply (t.home S W H i l).change
  have w := ((t.cruise S).beats W H).wobble i i hj (j := 2) (by decide) l l
  have y : (fire i j x • centerFlag).nd (fire i 2 x • centerFlag) ≤ₐ[2] z.main.G.ofReal 0 := by
    simpa [Pas.Roll.wobble] using! w
  rw [← Scale.res_std,std_zero,Scale.res_zero] at y; trop only [y]

lemma axis_cost (i : ℤ) {j : Fin 12} (hj : j < 8) (x y : ℝ) :
    Cost (fire i j (std x) • centerFlag) (fire i j (std y) • centerFlag)
      ((x-y)^2 * 2) := by
  rw [mul_comm]
  apply ((t.any_axis S W H i hj ((HasSt.of_std x).sub (.of_std y))).move (fire i j (std y))).change
  have k := ((t.cruise S).beats W H).add i j
    (HasSt.of_std y).bdd ((HasSt.of_std x).sub (.of_std y)).bdd
  rw [add_sub_cancel] at k
  rw [Flag.nd,Arena.Pt.d_comm]
  exact k

def axes (v : Phase) :=
  fire 0 0 (std v.1) • fire (-1) 1 (std v.2) • centerFlag


lemma axes_swap (x y) : axes S W H (x,y) =
    fire (-1) 1 (std y) • fire 0 0 (std x) • centerFlag := by
  have k := ((t.cruise S).beats W H).comm 0 (-1) (i := 0) (j := 1) (.inr (by decide))
    (HasSt.of_std x).bdd (HasSt.of_std y).bdd
  simp only [axes,← mul_smul,k.eq]

lemma axes_ray (i : ℤ) {x u} (l : HasSt x u) :
    (fire i 2 x • centerFlag).nd (axes S W H (back (r.θ z) (ray (r.θ z) i u))) ≺ 1 := by
  unfold axes
  apply ((t.cruise S).beats W H).formula i (by decide) l
  all_goals
    convert HasSt.of_std _ using 1
    simp [back,ray,Pas.Roll.va,Pas.Roll.vb]
    ring

lemma axes_zero : (centerFlag).nd (axes S W H 0) ≺ 1 := by
  have k := t.axes_ray S W H 0 HasSt.zero
  rw [show ray (r.θ z) 0 0 = 0 by simp [ray], back_zero] at k
  have m := t.home S W H 0 HasSt.zero
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at m
  let f := fire 0 2 0 • centerFlag
  have d : (centerFlag).nd f ≺ 1 := by
    rw [Flag.nd,Arena.Pt.d_comm]; exact m.tiny
  have s := (centerFlag).unitPt.d_triangle f.unitPt (axes S W H 0).unitPt
  unfold f at *
  trop only [d,k,s]


lemma rect_ready : (S.rect W H).Ready := by
  apply grid_ready _ (r.θ z) (axes S W H)
  · intro x y c
    rw [t.axes_swap,t.axes_swap]
    exact (t.axis_cost S W H 0 (j := 0) (by decide) x y).move _
  · intro x y c
    unfold axes
    exact (t.axis_cost S W H (-1) (j := 1) (by decide) x y).move _
  · intro k
    match k with
    | Token.zero =>
      change (centerFlag).nd (axes S W H (back (r.θ z) 0)) ≺ 1
      rw [back_zero]; exact t.axes_zero S W H
    | Token.tap i _ l => exact t.axes_ray S W H i (has_sts l)
    | Token.pair v =>
      change ((fire 0 0 (std v.1) * fire (-1) 1 (std v.2)) • centerFlag).nd
        (axes S W H (back (r.θ z) (two (r.θ z) v))) ≺ 1
      rw [back_two S.sin,axes,mul_smul,Flag.nd,Arena.Pt.d_self]
      trop
