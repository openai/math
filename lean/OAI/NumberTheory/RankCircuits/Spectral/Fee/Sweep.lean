/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Hull
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Tally

variable {G : Scale}
set_option synthInstance.maxSize 4096

namespace Arena.Pt

/-- Cost bound for constant-budget steps. -/
theorem total_budget (f : ℕˢ → G.R) {n} (hn : G.Mod (n : ℕˢ)) {b}
    (h : ∀ i < n, f (i+1) - f i ≤ b) (lf : Legal f := by legal) :
    f n - f 0 ≤ G.res n * b := by
  have := Scale.small_hFin hn
  have q : Scale.sum (fun _ : HFin n => b) = G.res n * b := by
    rw [Scale.sum_const (I := HFin n) (c := b),show hcard (HFin n) = n by standardize; simp]
  rw [← lf.sum_step,← q]
  focus_sum
  exact fun i => h (hval i) (by standardize; exact i.isLt)

variable {A : Arena G} [A.BoxCompact] {V : A.Obj}

/-- Sequence sweep. -/
theorem sweep (x : ℕˢ → V.Pt) (lx : Legal x) {n : ℕˢ} (hn : G.Mod n) :
    ∃ U W : V.Pt, (∀ i ≤ n, x i ≤ U ∧ W ≤ x i) ∧
      (∀ (f : V.Aut) a, (∀ i ≤ n, f (x i) ≤ (x i).shift a) →
        f U ≤ U.shift a ∧ f W ≤ W.shift a) ∧
      (∀ b, (∀ i < n, (x (i+1)).owe (x i) 0 ≤ b) →
        U.tr - (x 0).tr ≤ G.res n * b) ∧
      (∀ c, (∀ i < n, (x i).owe (x (i+1)) 0 ≤ c) →
        (x 0).tr - W.tr ≤ G.res n * c) := by
  have hs : G.Small (HFin (n+1)) := by
    have : ((n+1:ℕˢ):ℝˢ) = n+1 := by standardize; simp
    apply Scale.small_hFin; trop
  have ne : Nonempty (HFin (n+1)) := by standardize; exact ⟨0⟩
  let t (j) (a : HFin (n+1)) := x (min j (hval a))
  have lt : Legal t := by unfold t; legal
  let u j := hull (t j)
  let w j := core (t j)
  have trap (i j) (ij : i ≤ j) (hi : i ≤ n) : x i ≤ u j ∧ w j ≤ x i := by
    obtain ⟨a,e⟩ : ∃ a : HFin (n+1), hval a = i := by
      standardize with hi; exact ⟨⟨i,by omega⟩,rfl⟩
    rw [show x i = t j a by unfold t; rw [e,min_eq_right ij]]
    exact ⟨le_hull (by legal) a,core_le (by legal) a⟩
  have h₀ : u 0 = x 0 ∧ w 0 = x 0 := by
    obtain ⟨l,r⟩ := trap 0 0 le_rfl (by standardize; omega)
    refine ⟨le_antisymm ((hull_iff (by legal)).mpr fun a => ?_) l,
      le_antisymm r ((core_iff (by legal)).mpr fun a => ?_)⟩ <;>
      unfold t <;> rw [min_eq_left (by standardize; omega)]
  have step (i) : u (i+1) ≤ x (i+1) ⊔ u i ∧ w i ⊓ x (i+1) ≤ w (i+1) := by
    have split (a) : t (i+1) a = x (i+1) ∨ t (i+1) a = t i a := by
      unfold t
      rcases (show i+1 ≤ hval a ∨ hval a ≤ i by standardize; omega) with l|r
      · left; rw [min_eq_left l]
      · right; rw [min_eq_right (r.trans (by standardize; omega)),min_eq_right r]
    constructor
    · refine (hull_iff (by legal)).mpr fun a => ?_
      rcases split a with e|e <;> rw [e]
      · exact le_sup_left
      exact (le_hull (by legal) a).trans le_sup_right
    · refine (core_iff (by legal)).mpr fun a => ?_
      rcases split a with e|e <;> rw [e]
      · exact inf_le_right
      exact inf_le_left.trans (core_le (by legal) a)
  refine ⟨u n,w n,fun i hi => trap i n hi hi,?_,?_,?_⟩
  · intro f a h
    have e (j) : f (t n j) ≤ (t n j).shift a := h _ (min_le_left ..)
    constructor
    · unfold u
      rw [map_hull (by legal), hull_iff (by legal)]
      exact fun j => (e j).trans (shift_mono (le_hull (by legal) j) le_rfl)
    · rw [← shift_le_shift _ _ (-a),shift_neg_shift]
      unfold w
      refine (core_iff (by legal)).mpr fun j => ?_
      rw [← shift_le_shift _ _ a,shift_shift,neg_add_cancel,shift_zero]
      exact ((f.le_iff ..).mpr (core_le (by legal) j)).trans (e j)
  · intro b h
    rw [← h₀.1]
    refine total_budget (fun i => (u i).tr) hn (fun i hi => ?_) (by unfold u; legal)
    refine le_trans ?_ (((x (i+1)).owe_antitone _ _ (trap i i le_rfl hi.le).1 0).trans (h i hi))
    rw [owe_eq,shift_zero]
    exact sub_le_sub (tr_mono (step i).1) le_rfl
  · intro c h
    rw [← h₀.2,← neg_sub_neg]
    refine total_budget (fun i => -(w i).tr) hn (fun i hi => ?_) (by unfold w; legal)
    refine le_trans ?_ ((owe_mono _ _ _ _ (trap i i le_rfl hi.le).2 le_rfl le_rfl).trans (h i hi))
    rw [owe_eq,shift_zero]
    cash [tr_mono (step i).2,(w i).tr_inf_add_tr_sup (x (i+1))]

end Arena.Pt
end OAI.NumberTheory.RankCircuits
