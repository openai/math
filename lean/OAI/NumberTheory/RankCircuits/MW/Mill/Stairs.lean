/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Optimization
public import OAI.NumberTheory.RankCircuits.HX.Compact
public import OAI.NumberTheory.RankCircuits.MW.Mill.Bid
public import OAI.NumberTheory.RankCircuits.MW.Dial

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

namespace Mill

open scoped Bounds
set_option linter.unusedSectionVars false

variable (z : Mill B X)

def value (t : G.R) (U : X.Sub) := z.bid U + t * B.len U

def Best (t : G.R) (U : X.Sub) : Prop :=
  ∀ W, z.value t W ≤ₐ[B.r] z.value t U

@[legal] theorem legal_value : Legal z.value := by unfold value; legal

variable [z.Good]

theorem best_bot : z.Best 0 ⊥ := by
  intro W
  simp only [value, zero_mul]
  trop only [z.bid_bot,z.bid_le_d W,Good.d_upper (z:=z) W]

private theorem low_aux {t : G.R} (tm : t ≼ₐ[z.b] 1) {U}
    (h : z.value t ⊥ ≤ₐ[z.b] z.value t U) :
    z.a.d U ≼ₐ[z.b] 1 := by
  simp only [value,len_bot] at h
  trop only [h,z.bid_bot,z.len_bounds U,z.bid_le_d U,Good.d_upper (z:=z) U,tm]


theorem best_top {t : G.R} (tm : t ≼ₐ[z.b] 1) (hi : z.budget ≤ t) : z.Best t ⊤ := by
  have cheap (U) (h : z.a.Cheap U) : z.value t U ≤ₐ[B.r] z.value t ⊤ := by
    unfold value
    rw [Good.len z]
    trop +ring only [z.bid_slope h, z.len_bounds U, hi, (t - z.budget) * (1 - B.len U)]
  intro U
  rcases le_total (z.value t U) (z.value t ⊥) with h|h
  · trop only [h, cheap ⊥ z.a.cheap_bot]
  · exact cheap U (by trop only [z.low_aux tm (U := U) (by trop only [h])])

namespace Best

variable {z} {t : G.R} {U : X.Sub}

theorem low (h : z.Best t U) (tm : t ≼ₐ[z.b] 1) : z.a.d U ≼ₐ[z.b] 1 :=
  z.low_aux tm (by trop only [h ⊥])

theorem cheap (h : z.Best t U) (tm : t ≼ₐ[z.b] 1) : z.a.Cheap U := by
  trop only [h.low tm]

theorem det (h : z.Best t U) (tm : t ≼ₐ[z.b] 1) (W) :
    z.det W + t * B.len W ≤ₐ[z.b] z.det U + t * B.len U := by
  have us := z.bid_det (U := U) (by trop only [h.low tm])
  rcases le_total (z.det W + t * B.len W) 0 with hw|hw
  · have k := h ⊥
    simp only [value,len_bot] at k
    trop only [hw,us,k,z.bid_bot]

  · have k := h W
    unfold value at k
    have low : z.a.d W ≺ₐ[z.b] z.p := by
      trop only [z.det_le_d W, hw, Good.d_upper (z:=z) W, tm, z.len_bounds W]
    trop only [us,k,z.bid_det low]

/-- Closing down by a higher optimizer. -/
theorem close (h : z.Best t U) (tm : t ≼ₐ[z.b] 1)
    {W} (w : z.a.Cheap W) {s : G.R} (st : s ≤ t) :
    z.value s W ≤ₐ[B.r] z.value s (W ⊓ U) := by
  have k := h (W ⊔ U)
  unfold value at *
  have e : s * B.len W + t * B.len U ≤
      s * B.len (W ⊓ U) + t * B.len (W ⊔ U) := by
    cash only [st,B.len_inf_sup W U,
      B.len_mono (show W ⊓ U ≤ W from inf_le_left)]
  trop only [e,k,z.bid_super w (h.cheap tm)]

end Best

variable (d : Dial G) (δ : G.R)

/-- Admissible price step for grid. -/
structure Step : Prop where
  nn : 0 ≤ δ
  high : z.budget ≤ δ * d.N
  cap : δ * d.N ≼ₐ[z.b] 1
  fine : δ * z.p ≺ₐ[z.b] 1
  small : d.N ≼ₐ[B.r] 1

variable {z d δ} in
theorem Step.mod (step : z.Step d δ) (i : d.points) :
    δ * d.tick i ≼ₐ[z.b] 1 := by
  have t : 0 ≤ d.tick i ∧ d.tick i ≤ d.N := by
    unfold Dial.tick Dial.N
    rtrop only [d.idx_bounds i,d.mod_n]
  trop only [step.cap,t]


variable {z d δ} in
theorem Step.small_cells (step : z.Step d δ) : G.res (hcard d.cells) ≼ₐ[B.r] 1 := by
  rw [d.card_cells]
  exact step.small

variable {z d δ} in
theorem Step.small_points (step : z.Step d δ) : G.res (hcard d.points) ≼ₐ[B.r] 1 := by
  rw [d.card_points]; push_cast
  have h := step.small; unfold Dial.N at h
  rtrop only [h,d.mod_n]

/-- Bid maximizers on a grid. -/
structure Stairs where
  cut : d.points → X.Sub
  legal_cut : Legal cut
  best (i) : z.Best (δ * d.tick i) (cut i)
  mono {i j} : d.idx i ≤ d.idx j → cut i ≤ cut j
  first : cut d.first = ⊥
  last : cut d.last = ⊤

attribute [legal] Stairs.legal_cut


/- A proxy attaining the bid on cheap cuts, with no spurious high
values on other cuts; reward regularity only needed for stairseeding.
See MW/Joint for concrete construction. -/
def Refined : Prop :=
  ∃ proxy : X.Sub → G.R,
    (∀ (d : Dial G) (δ : G.R),
      RewardOn (fun (i : d.points) (U : X.Sub) => proxy U + (δ * d.tick i) * B.len U)) ∧
    (∀ U, proxy U ≤ₐ[B.r] z.a.d U) ∧
    (∀ U, z.a.Cheap U → proxy U =ₐ[B.r] z.bid U)

private theorem seed [C.FullStock] (refined : z.Refined) (step : z.Step d δ) :
    ∃ x : d.points → X.Sub, Legal x ∧
      (∀ i, z.Best (δ * d.tick i) (x i)) ∧ x d.first = ⊥ ∧ x d.last = ⊤ := by
  classical
  obtain ⟨proxy,r,upper,eq⟩ := refined
  obtain ⟨y,ly,h⟩ := (stocked_sub (fun _ : d.points => X)).max _ (r d δ)
  refine ⟨fun i => if i = d.first then ⊥ else if i = d.last then ⊤ else y i,
    by legal, ?_, by simp, by simp [Ne.symm d.first_ne_last]⟩
  intro i; dsimp only
  split
  · subst i; simpa using z.best_bot
  split
  · subst i; simpa using z.best_top step.cap step.high
  · let t := δ * d.tick i
    have tm : t ≼ₐ[z.b] 1 := step.mod i
    have bot := h i ⊥
    change proxy _ + t * _ ≤ proxy _ + t * _ at bot
    rw [len_bot] at bot
    have yc : z.a.Cheap (y i) := by
      trop only [bot, upper (y i), eq ⊥ z.a.cheap_bot, z.bid_bot, tm,
        z.len_bounds (y i), Good.d_upper (z:=z) (y i)]
    have bound (W) (c : z.a.Cheap W) : z.value t W ≤ₐ[B.r] z.value t (y i) := by
      have better := h i W
      change proxy _ + t * _ ≤ proxy _ + t * _ at better
      unfold value
      trop only [better, eq W c, eq _ yc]
    intro W
    change z.value t W ≤ₐ[B.r] z.value t (y i)
    rcases le_total (z.value t W) (z.value t ⊥) with l|l
    · trop only [l, bound ⊥ z.a.cheap_bot]
    · exact bound W (by trop only [z.low_aux tm (U:=W) (by trop only [l])])

theorem staircase [C.FullStock] (refined : z.Refined) (step : z.Step d δ) : Nonempty (z.Stairs d δ) := by
  classical
  obtain ⟨x,lx,b,f,l⟩ := z.seed d δ refined step
  let p (i j : d.points) := if d.idx i ≤ d.idx j then x j else ⊤
  have lp : Legal p := by unfold p; legal
  have self_le (i) : Sub.meet (p i) ≤ x i := by simpa [p] using Sub.meet_le (p i) i
  have sm := step.small_points
  refine ⟨⟨fun i => Sub.meet (p i), by legal, ?_, ?_, ?_, ?_⟩⟩
  · intro i W
    have k := meet_telescope (z.value (δ * d.tick i)) (p i) (x i)
    rw [inf_eq_right.mpr (self_le i)] at k
    have cheapX (j) := (b j).cheap (step.mod j)
    have k' : z.value (δ * d.tick i) (x i) - z.value (δ * d.tick i) (Sub.meet (p i)) ≤ₐ[B.r] 0 := by
      rw [←k]
      focus_sum; intro j
      have w : z.a.Cheap (x i ⊓ strip (p i) (past j)) :=
        z.base.inf (cheapX i) <| z.base.meet sm <| by
          intro k
          split
          · unfold p; split; exact cheapX _; exact z.base.top
          · exact z.base.top
      by_cases ij : d.idx i ≤ d.idx j
      · rw [show p i j = x j by simp [p,ij]]
        trop only [(b j).close (step.mod j) w
          (mul_le_mul_of_nonneg_left (d.tick_mono ij) step.nn)]
      · rw [show p i j = ⊤ by simp [p,ij], inf_top_eq]
        trop only
    trop only [b i W,k']
  · intro i j h
    refine Sub.meet_mono ?_
    intro k
    by_cases jk : d.idx j ≤ d.idx k
    · simp [jk,h.trans jk]
    · simp [jk]
  · apply bot_unique
    simpa [f] using self_le d.first
  · apply top_unique
    refine Sub.le_meet ?_
    intro j
    split
    · rename_i hj
      have : j = d.last := by standardize with hj; ext; simp at hj ⊢; omega
      rw [this,l]
    · exact le_rfl

end Mill
end OAI.NumberTheory.RankCircuits.MW
