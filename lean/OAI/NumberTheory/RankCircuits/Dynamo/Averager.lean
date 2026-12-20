/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Dyad

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

def Room (e : Template) := ∃ n, Ready n e ∧ 2*n ≤ depthMax

theorem Room.short {e} (h : Room e) : Short e :=
  let ⟨n,r,b⟩ := h
  ⟨n,r,by xrtrop +cash⟩

theorem Room.tree {e} (h : Room e) {i d} (k : d ≤ height i) (r) :
    (Zoom.tree (len i) e d r).Good :=
  let ⟨_,a,b⟩ := h
  (a.tree (len_bounds i) d r).good (by xrtrop +cash)

theorem Room.predict {e} (h : Room e) (i) : (Zoom.predict i e).Good :=
  h.tree le_rfl 0

@[legal] theorem legal_tree : Legal tree := by
  obtain ⟨F,e⟩ : ∃ F : ℕˢ ⟶ᵢ TemplateT ⟶ᵢ ℕˢ ⟶ᵢ ℕˢ ⟶ᵢ TemplateT,
      ∀ a b c d, tree a b c d = F a b c d := by
    standardize; exact ⟨_, fun a b c d => rfl⟩
  rw [show tree = fun a b c d => F a b c d by funext a b c d; exact e ..]
  legal

@[legal] theorem legal_tries : Legal tries := by
  obtain ⟨F,e⟩ : ∃ F : ℕˢ ⟶ᵢ TemplateT ⟶ᵢ ℕˢ ⟶ᵢ TemplateT,
      ∀ a b c, tries a b c = F a b c := by
    standardize; exact ⟨_, fun a b c => rfl⟩
  rw [show tries = fun a b c => F a b c by funext a b c; exact e ..]
  legal

@[legal] theorem legal_shape : Legal shape := by
  obtain ⟨F,e⟩ : ∃ F : ℕˢ ⟶ᵢ TemplateT,
      ∀ a, shape a = F a := by
    standardize; exact ⟨_, fun a => rfl⟩
  rw [show shape = fun a => F a by funext a; exact e ..]
  legal

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

def branch (i : ℕˢ) (e : Template) (t : ℝˢ) (d r : ℕˢ) :=
  v.knot (tree (len i) e d r) t

def mean (i : ℕˢ) (e : Template) (t : ℝˢ) :=
  v.knot (predict i e) t

def error (i : ℕˢ) (e : Template) (t : ℝˢ) :=
  (v.knot e t).d (v.mean i e t)

@[legal] theorem legal_branch : Legal v.branch := by unfold branch; legal
@[legal] theorem legal_mean : Legal v.mean := by unfold mean; legal

@[trop_trigger error] theorem error_nonneg (i e t) : 0 ≤ v.error i e t := Pt.d_nonneg ..

variable (i : ℕˢ) {e : Template} (h : Room e) (t : ℝˢ)
include h

theorem branch_base (r) :
    v.branch i e t 0 r = (v.knot e t).seg (v.guess e (len i) r t) (1/2) := by
  have g := h.tree (show 0 ≤ height i by xrtrop +cash) r
  rw [tree_zero] at g
  rw [branch,tree_zero,show (1/2:𝕜) = ρ (1/2) by xrtrop]
  exact v.D.out_blend _ _ h.short.good (h.short.pred (len_bounds i) r) g (by norm_num)

theorem branch_step {d} (k : d < height i) (r) :
    v.branch i e t (d+1) r =
      (v.branch i e t d r).seg (v.branch i e t d (r + width d)) (1/2) := by
  have g := h.tree (show d+1 ≤ height i by xrtrop +cash) r
  rw [tree_succ] at g
  rw [branch,tree_succ,show (1/2:𝕜) = ρ (1/2) by xrtrop]
  exact v.D.out_blend _ _ (h.tree k.le _) (h.tree k.le _) g (by norm_num)

theorem mean_le (Y : V.Pt) {C}
    (b : (v.knot e t).d Y ≤ C)
    (a : ∀ r, r < len i → (v.guess e (len i) r t).d Y ≤ C) :
    (v.mean i e t).d Y ≤ C := by
  refine dyad_le i (fun d r => (v.branch i e t d r).d Y) (by legal) ?_ C ?_
  · intro d k r
    rw [v.branch_step i h t k]
    apply le_trans (mul_le_mul_of_nonneg_left (Pt.d_seg _ _ _ (by norm_num) (by norm_num))
      (by norm_num))
    cash
  intro r k
  rw [v.branch_base i h t]
  exact (Pt.d_seg _ _ _ (by norm_num) (by norm_num)).trans (by cash [a r k])

theorem mean_pair {e'} (h' : Room e') {C}
    (b : (v.knot e t).d (v.knot e' t) ≤ C)
    (a : ∀ r, r < len i → (v.guess e (len i) r t).d (v.guess e' (len i) r t) ≤ C) :
    (v.mean i e t).d (v.mean i e' t) ≤ C := by
  refine dyad_le i (fun d r => (v.branch i e t d r).d (v.branch i e' t d r)) (by legal) ?_ C ?_
  · intro d k r
    rw [v.branch_step i h t k,v.branch_step i h' t k]
    apply le_trans (mul_le_mul_of_nonneg_left
      (Pt.d_seg_diag _ _ _ _ (by norm_num) (by norm_num)) (by norm_num))
    cash
  intro r k
  rw [v.branch_base i h t,v.branch_base i h' t]
  exact (Pt.d_seg_diag _ _ _ _ (by norm_num) (by norm_num)).trans (by cash [a r k])

/-- Jensen with losses recorded on each offset by a primitive F. -/
theorem mean_gap (Y : V.Pt) (C)
    (F : ℕˢ → 𝕜) (lf : Legal F)
    (loss : ∀ r, r < len i →
      (v.guess e (len i) r t).d Y ^ 2 - v.defect e (len i) r t ^ 2 / 2 +
      (F (r+1)-F r) ≤ C) :
    F (len i) - F 0 ≤ rn (len i) *
      (C - (2*(v.mean i e t).d Y ^ 2 - (v.knot e t).d Y ^ 2)) := by
  have cn (x y : V.Pt) := Pt.d_seg_sq x y Y (show (0:𝕜) ≤ 1/2 by norm_num) (by norm_num)
  refine dyad i
    (fun d r => 2*(v.branch i e t d r).d Y ^ 2 - (v.knot e t).d Y ^ 2)
    (by legal) ?_ F lf C ?_
  · intro d k r
    rw [v.branch_step i h t k]
    cash [cn (v.branch i e t d r) (v.branch i e t d (r + width d))]
  intro r k
  rw [v.branch_base i h t]
  unfold defect at loss
  cash [loss r k, cn (v.knot e t) (v.guess e (len i) r t)]

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
