/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.EllipticRank.Down.Step
public import OAI.NumberTheory.RankCircuits.VF.Inspection
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable {G : Scale} {x y : ℝˢ} {f : ℝˢ → G.R}

theorem Regular.add (a : Regular x) (b : Regular y) : Regular (x+y) := by trop

private theorem linear_le (g : gS ≤ G) (l : Legal f)
    (h : ∀ x y, Regular x → Regular y → f (x+y) =ₐ[G.res gS.v] f x + f y)
    (a : Regular x) (b : Regular y) (e : x ≤ y) :
    f x / G.res x ≤ₐ[G.res gS.v] f y / G.res y := by
  let q z := f z - G.res z * (f y / G.res y)
  have add t s (u : Regular t) (v : Regular s) :
      q (t+s) =ₐ[G.res gS.v] q t + q s := by
    unfold q; rw [Scale.res_add (by trop) (by trop),add_mul]
    trop only [h _ _ u v]
  have qy : q y = 0 := sub_eq_zero.mpr (mul_div_cancel₀ _ (by rtrop)).symm
  have hx : 0 < x := a.1
  obtain ⟨z,range,orbit⟩ : ∃ z : ℕˢ ⟶ᵢ ℝˢ, (∀ i, y ≤ z i ∧ z i ≤ 2*y) ∧
      ∀ i, z i + x = z (i+1) ∨ z i + x = z (i+1) + y := by
    standardize with hx e
    norm_num
    let F u := if u+x ≤ 2*y then u+x else u+x-y
    refine ⟨fun i => F^[i] y,?_,fun i => ?_⟩
    · intro i
      dsimp only
      induction i with
      | zero => simp; linarith
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        dsimp [F]; split <;> constructor <;> linarith
    · dsimp only
      rw [show i+1 = Nat.succ i from rfl,Function.iterate_succ_apply']
      dsimp [F]; split <;> simp
  have uz i : Regular (z i) := by trop [range i]
  have : Legal (fun i => G.res (z i)) :=
    G.legal_res_of_mod (by legal) fun i => by trop [uz i]
  obtain ⟨i,_,m⟩ := (show Legal (fun i => q (z i)) by unfold q; legal).has_step
  have step : q (z i+x) ≤ₐ[G.res gS.v] q (z i) := by
    rcases orbit i with v|v <;> rw [v]
    · trop only [m]
    · trop only [m,qy,add _ _ (uz (i+1)) b]
  have n : q x ≤ₐ[G.res gS.v] (0 : G.R) := by trop only [step,add _ x (uz i) a]
  rw [AlmostLE, ← mul_div_cancel₀ (f y / G.res y) (show G.res x ≠ 0 by rtrop)]
  rw [← mul_div_assoc, ← sub_div]
  change max (q x / G.res x) 0 ≺ₐ[G.res gS.v] 1
  rtrop only [n,g,a]

/-- Additivity through gS for positive regular widths
implies proportionality through gS. Use a non-increasing step after subtracting a linear
function; a smaller width acts by rotation after quotienting by the larger. -/
theorem linear (g : gS ≤ G) (l : Legal f)
    (h : ∀ x y, Regular x → Regular y → f (x+y) =ₐ[G.res gS.v] f x + f y)
    (a : Regular x) (b : Regular y) :
    f x / G.res x =ₐ[G.res gS.v] f y / G.res y := by
  wlog e : x ≤ y
  · exact (this g l h b a (le_of_not_ge e)).symm
  have p := linear_le g l h a b e
  have m := linear_le (f := fun x => -f x) g (by legal)
    (fun x y a b => by trop only [h x y a b]) a b e
  rw [neg_div, neg_div] at m
  trop only [m,p]

end OAI.NumberTheory.RankCircuits.VF
