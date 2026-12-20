/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Basic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
open Tally Book Book.Label IPred
variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj}

section
variable {I : NSA.Obj.{0}} [G.Small I]

open scoped Classical in
def strip (U : I → X.Sub) (P : IPred I) :=
  ⋀ₕ i, (if i ∈ P then U i else ⊤)

@[legal] theorem legal_strip : Legal (fun (U : I → X.Sub) => strip U) := by
  unfold strip; legal

@[simp] theorem strip_empty (U : I → X.Sub) : strip U emptyP = ⊤ := by simp [strip]
@[simp] theorem strip_full (U : I → X.Sub) : strip U fullP = Sub.meet U := by simp [strip]

theorem strip_le {U : I → X.Sub} {P : IPred I} {i : I} (h : i ∈ P) :
    strip U P ≤ U i := by
  classical
  simpa [strip,h] using Sub.meet_le (fun i => if i ∈ P then U i else ⊤) i

theorem le_strip {U : I → X.Sub} {P : IPred I} {D : X.Sub}
    (h : ∀ i ∈ P, D ≤ U i)
    (l : Legal U := by legal) :
    D ≤ strip U P :=
  Sub.le_meet (fun i => by split; exact h i ‹_›; exact le_top)


theorem strip_plus (U : I → X.Sub) (i : I) (P : IPred I)
    (l : Legal U := by legal) :
    strip U (plus i P) = strip U P ⊓ U i :=
  le_antisymm
    (le_inf (le_strip fun _ hj => strip_le (by simp [hj])) (strip_le (by simp)))
    (le_strip fun j hj => by
      rcases mem_plus.mp hj with rfl|hj
      · exact inf_le_right
      · exact le_trans inf_le_left (strip_le hj))

theorem meet_telescope (d : X.Sub → G.R) (U : I → X.Sub) (D : X.Sub)
    (hd : Legal d := by legal) (hu : Legal U := by legal) :
    Scale.sum (fun i =>
      d (D ⊓ strip U (past i)) - d (D ⊓ strip U (past i) ⊓ U i)) =
      d D - d (D ⊓ Sub.meet U) := by
  simpa only [neg_sub_neg, strip_empty, strip_full, strip_plus U _ _ hu,
    inf_assoc, inf_top_eq] using telescope (fun P => - d (D ⊓ strip U P))

end

namespace Book.Label

variable {a : B.Label X}

theorem Solid.preimage (sa : a.Solid) {V : C.Obj} {b : B.Label V}
    (sb : b.Solid) {f} (h : a.Arrow b f)
    {U} (u : b.Cheap U) : a.Cheap (f.preimage U) := by
  simpa [Hom.stop] using (sa.cut sb h sa.top u).1

theorem Solid.meet (sa : a.Solid)
    {I : NSA.Obj.{0}} [G.Small I] [Nonempty I]
    (small : G.res (hcard I) ≼ₐ[B.r] 1)
    {U : I → X.Sub} (u : ∀ i, a.Cheap (U i))
    (hu : Legal U := by legal) :
    a.Cheap (Sub.meet U) := by
  have := G.small_hFinite I
  have T := meet_telescope a.d U ⊤
  simp only [top_inf_eq] at T
  obtain ⟨i,le⟩ : ∃ i, a.d ⊤ - a.d (Sub.meet U) ≤ G.res (hcard I) *
      (a.d (strip U (past i)) - a.d (strip U (past i) ⊓ U i)) := by
    rw [← T]
    let f := fun i => a.d (strip U (past i)) - a.d (strip U (past i) ⊓ U i)
    rw [sum_avg f]
    obtain ⟨_,i,_,le⟩ := avg_range (f := f) (by legal)
    exact ⟨i, mul_le_mul_of_nonneg_left le (G.small_card_pos I).le⟩
  trop only [le,a.supermod (strip U (past i)) (U i),
    sa.upper (strip U (past i) ⊔ U i),u i,G.small_card_pos I,small,
    sa.top, sa.upper (Sub.meet U)]

end Book.Label


namespace Mill
open scoped Bounds
variable (z : Mill B X) [z.Good]

/-- The core evaluations force all source degrees nonpositive. -/
theorem source_upper (D) : z.s.d D ≤ₐ[B.r] 0 := by
  have T := meet_telescope z.s.d (fun j => (z.f j).preimage ⊥) D
  rw [show Sub.meet _ = _ from (Good.separate (z:=z)), inf_bot_eq, d_bot, sub_zero] at T
  rw [← T]
  have := z.J_mod
  focus_sum
  intro j
  generalize D ⊓ strip _ (past j) = A
  change z.s.d A - z.s.d ((z.f j).stop A ⊥) ≤ₐ[B.r] _
  trop only [(Good.core j).grade A ⊥,
    Good.d_upper (z:=z) ((z.f j).pass A ⊥), z.a.d_bot]

theorem source : z.s.Solid where
  len := by rw [Good.width]; exact z.w_mod
  upper D := by trop only [z.source_upper D]
  top := by trop only [Good.s_top (z:=z)]

end Mill
end OAI.NumberTheory.RankCircuits.MW
