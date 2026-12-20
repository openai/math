/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Rates
public import OAI.NumberTheory.RankCircuits.Dynamo.Consistency

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

variable {i j : ℕˢ} {t : ℝˢ}

/-- Strict improvement inside the next envelope. -/
theorem Bound.improve {v : Voice E V} {B C} (h : v.Bound i B) (g : Envelope C)
    (cap : ∀ j t, j ≤ len (i+1) → Here t →
      v.defect (shape (i+1)) (len (i+1)) j t ≤ C t)
    (k : j ≤ len (i+1)) (a : Here t) (decay : pull * B t ≺ C t) :
    v.defect (shape (i+1)) (len (i+1)) j t < C t := by
  have r := room_shape (show i+1 ≤ rounds by xrtrop +cash [h.limit])
  refine (cap j t k a).lt_of_ne ?_
  intro eq
  have d := g.deep a (by
    rw [← eq]
    rtrop only [v.defect_le r.short (len_bounds (i+1)) a.wide j])
  have pos := g.pos a
  suffices v.Quiet (shape (i+1)) (i+1) t ((1+pull^2)*C t) from
    this.consistency k (by rw [eq]; unfold Tight; xtrop only [pos,p_est])
  refine ⟨r,drift_small h.limit,by cash,?_,?_⟩
  · intro s l n kl
    exact (cap l s kl (d.here n)).trans (g.ratio d n)
  intro s n
  have b : |s-t| ≤ 8*T := by trop
  trop only [decay,pos,p_est,h.env.pos (d.here b),h.env.ratio d b,h.residual (d.here b)]

theorem refinement : ∀ i j t, (i ≤ rounds ∧ j ≤ len i ∧ Here t) →
    v.defect (shape i) (len i) j t ≤ goal i t := by
  refine surplus3 _ _ _ (by legal) (by legal) (by legal) ?_ ?_
  · refine codeMask _ _ _ ?_ (encodeTest _)
    unfold defect guess
    refine v.codeDD _ _ (by is_internal) (by is_internal) (by is_internal) ?_
    unfold goal
    code_via [encodeNat (fun x => ifst x) rounds (by xtrop +cash),
      envelope_snow.coded.pull (fun x => isnd (isnd x))]
    intro x y e b p q; rw [e p.1 q.1,b]
  rintro M p bar n j t ⟨level,k,a⟩
  rcases back n with rfl|⟨i,rfl⟩
  · rw [len_zero] at k
    rw [shape_zero,len_zero,goal,rate_zero]
    rtrop only [p,v.seed_defect k a,envelope_snow.pos a]
  have lim : i < rounds := by xrtrop +cash
  have cap l (g : l ≤ rounds) x t (k : x ≤ len l) (a : Here t) :
      v.defect (shape l) (len l) x t ≤ M + goal l t := by
    rw [add_comm]
    exact bar _ _ _ ⟨g,k,a⟩
  have old : v.Bound i (fun s => M + goal i s) :=
    ⟨lim,(envelope_goal i).add p.le,cap i lim.le _ _⟩
  rw [add_comm _ M]
  apply old.improve ((envelope_goal (i+1)).add p.le) (cap (i+1) level) k a
  trop only [p,goal_decay i a,(envelope_goal (i+1)).pos a,p_est]

theorem bound_goal (h : i < rounds) : v.Bound i (goal i) :=
  ⟨h,envelope_goal i,fun k a => v.refinement _ _ _ ⟨h.le,k,a⟩⟩

theorem round_defect (k : j ≤ 2) (b : |t| ≤ 2*horizon) :
    v.defect (shape rounds) 2 j t ≤ ρ (spring/U^12) := by
  rw [← len_rounds] at k ⊢
  exact (v.refinement _ _ _ ⟨le_rfl,k,by unfold Here; trop⟩).trans (goal_last b)

theorem track_round (b : |t| ≤ 2*horizon) :
    (v.knot (shape rounds) t).d (v.spark t) ≤ ρ (U^909) := by
  have n : 0 < rounds := by xrtrop +cash [stride_rounds]
  have a : Here t := by unfold Here; trop
  obtain ⟨i,k,s⟩ := step_exists
    (F:=fun i => - (v.knot (shape i) t).d (v.spark t))
    (by legal) n (by rtrop)
  rw [shape_zero,Pt.d_comm (v.knot seed t) (v.spark t)] at s
  have tri := (v.knot (shape (i+1)) t).d_triangle (v.knot (shape i) t) (v.spark t)
  rtrop [(v.bound_goal k).change a,goal_small i b,v.spark_to_seed a.wide]

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
