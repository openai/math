module
public import OAI.NumberTheory.RankCircuits.Dynamo.Bowl
public import OAI.NumberTheory.RankCircuits.Dynamo.Averager

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

def pass (i : ℕˢ) := tries (i+1) (shape i)

@[legal] theorem legal_pass : Legal pass := by unfold pass; legal

theorem pass_zero (i) : pass i 0 = shape i := tries_zero ..
theorem pass_last (i) : pass i iters = shape (i+1) := (shape_succ _).symm

theorem room_shape {i} (h : i ≤ rounds) : Room (shape i) :=
  ⟨_,shape_ready i, by xrtrop +cash⟩

theorem room_pass {i} (h : i < rounds) {n} (k : n ≤ iters+1) : Room (pass i n) :=
  ⟨_,(shape_ready i).tries _ _,by xrtrop +cash⟩

namespace Voice
variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

variable {i : ℕˢ}

theorem pass_step (h : i < rounds) {n} (k : n ≤ iters) (t) :
    v.knot (pass i (n+1)) t =
      (v.mean (i+1) (pass i n) t).seg (v.knot (shape i) t) pull := by
  have e : pass i (n+1) = blend damp (predict (i+1) (pass i n)) (shape i) :=
    tries_succ ..
  have g := (room_pass h (show n+1 ≤ iters+1 by xrtrop +cash)).short.good
  rw [e] at g ⊢
  exact v.D.out_blend _ _
    ((room_pass h (by xrtrop +cash)).predict _) (room_shape h.le).short.good g (by trop)

/-- Applying the (i+1)-predictor under a bowl bound relative to an i-arc. -/
theorem pass_bowl (h : i < rounds) {B} (g : Envelope B) {x} (m : Room x) {M}
    (bar : ∀ j t, j ≤ len i → Here t →
      (v.knot x t).d (v.guess (shape i) (len i) j t) ≤ bowl i j * B t + M)
    {j t} (k : j ≤ len i) (b : bowl i j ≤ 11) (d : Deep t) :
    (v.mean (i+1) x t).d (v.guess (shape i) (len i) j t) ≤
      (bowl i j + pull) * B t + M := by
  have ht : Here t := d.here (by trop)
  have pos := g.pos ht
  have bar' l s (a : l ≤ len i) (n : |s-t| ≤ 8*T) :
      (v.knot x s).d (v.guess (shape i) (len i) l s) ≤
        bowl i l * ((1+pull^2)*B t) + M :=
    (bar l s a (d.here n)).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (g.ratio d n)
        (by cash [bowl_bounds a])) _)
  apply v.mean_le _ m
  · cash [bar j t k ht,p_bounds]
  intro r hr
  let s := len (i+1)-r
  have sum : r+s = len (i+1) := by unfold s; xrtrop +cash only [hr]
  have margin := bowl_deep h k b
  have left : r ≤ j := by xrtrop +cash only [margin,hr]
  have right : j+s ≤ len i := by xrtrop +cash only [margin,sum]
  have o := v.overlap m.short (len_bounds (i+1)) t
    (room_shape h.le).short (len_bounds i) le_rfl sum.le left right
  rw [tsub_self,sum,guess_left,guess_right] at o
  have a := tick_bound (hr.le.trans (len_bounds _).2)
  have y := tick_bound (show s ≤ spanMax by xrtrop +cash only [sum])
  exact bowl_across h k o sum.le left right pos
    (bar' _ _ (by xrtrop +cash only [k]) (by trop))
    (bar' _ _ right (by trop))

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
