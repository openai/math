/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Score

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

def mom (X : V.Flag) (U : V.Sub) := X.moment U / V.dim
def dot (X Y : V.Flag) := X.pair Y / V.dim
def sqDist (X Y : V.Flag) := dot X X + dot Y Y - 2 * dot X Y

@[legal] theorem legal_mom : Legal (@mom G _ C V) := by unfold mom; legal
@[legal] theorem legal_dot : Legal (@dot G _ C V) := by unfold dot; legal
@[legal] theorem legal_sqDist : Legal (@sqDist G _ C V) := by unfold sqDist; legal

variable (X Y : V.Flag)

@[simp] theorem mom_bot : mom X ⊥ = 0 := by simp [mom]

theorem dot_lift : dot X Y = X.lift (mom Y) :=
  (X.lift_div Y.moment _).symm

theorem dot_comm : dot X Y = dot Y X := by unfold dot; rw [Flag.pair_comm]

theorem sqDist_comm : sqDist X Y = sqDist Y X := by
  unfold sqDist; rw [dot_comm X Y]; cash

@[simp] theorem dot_scale (a ma) :
    dot (X.scale a ma) Y = max (G.res a) 0 * dot X Y := by
  simp only [dot,Flag.scale_pair]; cash


@[simp] theorem mom_scale (a ma U) :
    mom (X.scale a ma) U = max (G.res a) 0 * mom X U := by
  unfold mom Flag.moment; rw [X.lift_scale _ a ma]; cash

theorem sqDist_frame {X Y : V.Flag} {F : V.Frame} (x : F.Code X) (y : F.Code Y) :
    sqDist X Y = Scale.sum (fun i => (x.res i - y.res i)^2 * F.mass i) / V.dim := by
  simp only [sqDist,dot,x.pair x,y.pair y,x.pair y]
  focus_sum
  intro; cash

@[simp] theorem sqDist_shift (a ma) : sqDist (X.shift a ma) (Y.shift a ma) = sqDist X Y := by
  obtain ⟨_,x,y,_⟩ := X.frame Y
  rw [sqDist_frame (x.shift a ma) (y.shift a ma),sqDist_frame x y]
  simp

theorem sqDist_clamp {a b} (hy : Y.Within a b) {ma mb} :
    sqDist (X.clamp a b ma mb) Y ≤ sqDist X Y := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [sqDist_frame (x.clamp a b ma mb) y,sqDist_frame x y]
  refine div_le_div_of_nonneg_right ?_ V.dim_nonneg
  focus_sum
  intro i
  rw [Frame.Code.res_clamp]
  rcases (F.mass_nonneg i).eq_or_lt with e|p
  · rw [← e];simp
  have m := (y.within_iff _ _).mp hy i p
  have t : G.res a ≤ y.res i ∧ y.res i ≤ G.res b := by
    unfold Frame.Code.res; rtrop
  cash

variable {X Y}

theorem dot_bound {a} (hx : X.box a) (hy : Y.box a) (p : 0 ≤ a)
    (m : G.Mod a := by score_mod) : |dot X Y| ≤ G.res a ^ 2 := by
  unfold dot
  cash only [hx.pair_bound hy p m,V.dim_nonneg]

theorem dot_small {a} {b : G.R} (hx : X.Within a 0) (hy : Y.Within a 0)
    (p : a ≤ 0) (m : a ≼ₐ[b.val] 1) : dot X Y ≼ₐ[b] 1 := by
  have h := dot_bound (a := -a)
    (hx.mono (by cash) (by cash)) (hy.mono (by cash) (by cash)) (by cash) (by rtrop)
  rtrop

/-- Negative layer formula. -/
theorem lift_neg_window {a} (hx : X.Within a 0) (p : a ≤ 0) (f)
    (ma : G.Mod a := by score_mod) (hf : Legal f := by legal) :
    X.lift f = lineInt a 0 (fun t => f (X.cut t) - f ⊤) ma := by
  layer t
  rw [Flag.cut_zero]
  rcases le_or_gt t a with e|e
  · simp [hx.low e,e.trans p,not_lt.mpr e]
  rcases le_or_gt t 0 with w|w
  · rw [ite_eq_left w, ite_eq_left (And.intro e w)]
  · simp [hx.high w,not_le.mpr w]


/-- Nonnegative cut levy. -/
structure Levy (V : C.Obj) where
  rate : V.Sub → G.R
  legal_rate : Legal rate
  nn (U) : 0 ≤ rate U
  bot : rate ⊥ = 0
  top : rate ⊤ = 0

namespace Levy
attribute [legal] legal_rate
attribute [simp] top bot
variable (h : Levy V) (X : V.Flag)

def cost : G.R := X.lift h.rate

@[legal] theorem legal_cost : Legal h.cost := by unfold cost; legal

theorem nonneg : 0 ≤ h.cost X := by
  rw [cost]; layer t; rw [Flag.cut_zero]
  split <;> simpa using h.nn (X.cut t)

theorem clamp (a b) {ma mb} :
    h.cost (X.clamp a b ma mb) ≤ h.cost X := by
  unfold cost; layer t; rw [Flag.cut_clamp]
  split_ifs <;> cash only [h.nn (X.cut t), h.top,h.bot]

@[simp] theorem shift (a ma) : h.cost (X.shift a ma) = h.cost X := by
  rw [cost,X.lift_shift _ a ma]; simp [cost]

@[simp] theorem scale (a ma) :
    h.cost (X.scale a ma) = max (G.res a) 0 * h.cost X := by
  rw [cost,X.lift_scale _ a ma, cost]

end Levy

end OAI.NumberTheory.RankCircuits.MW
