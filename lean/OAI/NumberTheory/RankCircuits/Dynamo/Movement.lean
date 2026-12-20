/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Pass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

structure Bound (i : ℕˢ) (B : ℝˢ → 𝕜) : Prop where
  limit : i < rounds
  env : Envelope B
  cap {j t} : j ≤ len i → Here t → v.defect (shape i) (len i) j t ≤ B t

namespace Bound

variable {v} {i : ℕˢ} {B : ℝˢ → 𝕜} (h : v.Bound i B)
include h

private theorem cap' {j t} (k : j ≤ len i) (a : Here t) :
    (v.knot (shape i) t).d (v.guess (shape i) (len i) j t) ≤ B t := h.cap k a

private theorem against_center (Y : V.Pt) {M t} (a : Here t)
    (bar : ∀ j, j ≤ len i →
      Y.d (v.guess (shape i) (len i) j t) ≤ bowl i j * B t + M) :
    Y.d (v.knot (shape i) t) ≤ 9*B t + M := by
  obtain ⟨j,k,e⟩ := bowl_center i
  apply (Y.d_triangle (v.guess (shape i) (len i) j t) _).trans
  rw [Pt.d_comm _ (v.knot _ _)]
  cash [bar j k,h.cap' k a]

theorem barrier : ∀ n j t, (n ≤ iters+1 ∧ j ≤ len i ∧ Here t) →
    (v.knot (pass i n) t).d (v.guess (shape i) (len i) j t) ≤ bowl i j * B t := by
  have lf : Legal B := h.env.legal_B
  refine surplus3 _ _ _ (by legal) (by legal) (by legal) ?_ ?_
  · refine codeMask _ _ _ ?_ (encodeTest _)
    unfold guess
    refine v.codeDD _ _ (by unfold pass; is_internal) (by is_internal) (by is_internal) ?_
    code_via [encodeNat (fun x => ifst (isnd x)) (len i) (by xtrop +cash),
      h.env.coded.pull (fun x => isnd (isnd x))]
    intro x y e b p q; rw [e p.2.1 q.2.1,b]
  rintro M p bar n j t ⟨s,k,a⟩
  have pos := h.env.pos a
  have cap := h.cap' k a
  have bb := bowl_bounds k
  by_cases big : ¬ bowl i j ≤ 11
  · apply lt_of_le_of_lt (Pt.d_triangle _ (v.knot (shape i) t) _)
    have c := h.against_center _ a (fun r b => bar n r t ⟨s,b,a⟩)
    cash
  push Not at big
  by_cases d : Deep t
  swap
  · have diam := v.distance (room_pass h.limit s).short.good
      ((room_shape h.limit.le).short.pred (len_bounds i) j) a.wide
    rw [← guess] at diam
    have lb := mt (h.env.deep a) d
    rtrop only [bb,p,diam,lb]
  rcases back n with rfl|⟨m,rfl⟩
  · rw [pass_zero]; cash
  have r : m ≤ iters+1 := by xrtrop +cash only [s]
  have z := v.pass_bowl h.limit h.env (room_pass h.limit r)
    (fun j t k a => bar m j t ⟨r,k,a⟩) k big d
  rw [v.pass_step h.limit (by xrtrop +cash only [s])]
  apply lt_of_le_of_lt (Pt.d_seg _ _ _ p_bounds.1 p_bounds.2)
  apply lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left z (sub_nonneg.mpr p_bounds.2))
    (mul_le_mul_of_nonneg_left cap p_bounds.1))
  cash only [p,pos,bb,p_est.1,pull*B t,pull*(bowl i j - 8)]

theorem movement {n t} (s : n ≤ iters+1) (a : Here t) :
    (v.knot (pass i n) t).d (v.knot (shape i) t) ≤ 9*B t := by
  rw [← add_zero (9*B t)]
  refine h.against_center _ a ?_
  intro j k; rw [add_zero]
  exact h.barrier _ _ _ ⟨s,k,a⟩

theorem change {t} (a : Here t) :
    (v.knot (shape (i+1)) t).d (v.knot (shape i) t) ≤ 9*B t := by
  rw [← pass_last]
  exact h.movement (by xrtrop +cash) a

end Bound
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
