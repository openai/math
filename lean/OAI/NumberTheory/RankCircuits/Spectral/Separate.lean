module

public import OAI.NumberTheory.RankCircuits.Spectral.Series

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Finset

/-- Finite sample interpolator; unlike the optimal RR basis this works
uniformly in non-positive degree too. -/
theorem interpolate (T : Theta) (d : ℤ) (z : Z) :
    ∃ (s : Finset Pt) (b : s → Z → ℂ),
      (∀ i, T.Sec d z (b i)) ∧
      ∀ f, T.Sec d z f → ∀ x, f x = ∑ i : s, b i x * f i.val.up := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Pt (d.toNat+1)
  let e := T.sample d z (fun i : s => i.val.up)
  have inj : Function.Injective e := by
    intro f g h
    refine Subtype.ext ((Theta.space_sec f).ext_finset (Theta.space_sec g) s (by omega) ?_)
    exact fun p hp => ⟨p.up, pr_up p, congrFun h ⟨p,hp⟩⟩
  obtain ⟨L, eL⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let b (i : s) := L (Pi.single i 1)
  have expansion (f : T.space d z) : f = ∑ i, e f i • b i := by
    calc
      _ = L (e f) := (DFunLike.congr_fun eL f).symm
      _ = _ := by simp only [b, ← map_smul, ← map_sum, ← Pi.single_smul,
        smul_eq_mul, mul_one, univ_sum_single]
  refine ⟨s, fun i => (b i).val, fun _ => Theta.space_sec _, fun f hf x => ?_⟩
  have := congrArg (fun g : T.space d z => g.val x) (expansion ⟨f, hf⟩)
  simpa [Submodule.coe_sum, Finset.sum_apply, e, Theta.sample_apply, mul_comm] using this

variable {X ι : Type*} {T : Theta}

theorem separate_two {d e : ℤ} {z w : Z} {F : Z → Z → ℂ}
    (h : ∀ y, T.Sec d z (fun t => F t y))
    (k : ∀ x, T.Sec e w (F x))
    (x y : X → Z) :
    (fun i => F (x i) (y i)) ∈ series T d z x * series T e w y := by
  obtain ⟨s,b,hb,interp⟩ := interpolate T d z
  have eqn : (fun i => F (x i) (y i)) =
      ∑ p : s, (fun i => b p (x i)) * (fun i => F p.val.up (y i)) := by
    funext i
    rw [Finset.sum_apply]
    exact interp _ (h _) _
  rw [eqn]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.mul_mem_mul (mem_series_of (hb p) _) (mem_series_of (k _) _)

open Function

variable [DecidableEq ι] {d : ι → ℤ} {z : ι → Z} {F : (ι → Z) → ℂ}
    (h : ∀ a y, T.Sec (d a) (z a) (fun t => F (update y a t)))

include h

private theorem separate_aux (s : Finset ι) (x : X → ι → Z)
    (fixed : ∀ a, a ∉ s → ∃ v, ∀ i, x i a = v) :
    (fun i => F (x i)) ∈ ∏ a ∈ s, series T (d a) (z a) (fun i => x i a) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    choose v hv using fun a => fixed a (by simp)
    rw [prod_empty]
    exact Submodule.mem_one.mpr ⟨F v, funext fun i =>
      show F v = F (x i) from congrArg F (funext fun a => (hv a i).symm)⟩
  | insert a s ha ih =>
    rw [prod_insert ha]
    obtain ⟨P,b,hb,interp⟩ := interpolate T (d a) (z a)
    let y (p : P) i := update (x i) a p.val.up
    have eqn : (fun i => F (x i)) =
        ∑ p : P, (fun i => b p (x i a)) * (fun i => F (y p i)) := by
      funext i
      rw [Finset.sum_apply]
      have e := interp _ (h a (x i)) (x i a)
      rw [update_eq_self] at e
      exact e
    rw [eqn]
    refine Submodule.sum_mem _ fun p _ =>
      Submodule.mul_mem_mul (mem_series_of (hb p) _) ?_
    have fix' : ∀ c, c ∉ s → ∃ v, ∀ i, y p i c = v := by
      intro c hc
      by_cases hca : c = a
      · exact ⟨p.val.up, fun _ => by simp [y, hca]⟩
      · simpa [y, hca] using fixed c (by simp [hca, hc])
    have eq : ∏ c ∈ s, series T (d c) (z c) (fun i => x i c) =
        ∏ c ∈ s, series T (d c) (z c) (fun i => y p i c) := by
      refine prod_congr rfl fun c hc => ?_
      have : c ≠ a := by rintro rfl; exact ha hc
      simp [y, this]
    rw [eq]
    exact ih (y p) fix'

theorem separate [Fintype ι] (x : X → ι → Z) :
    (fun i => F (x i)) ∈ ∏ a, series T (d a) (z a) (fun i => x i a) :=
  separate_aux h univ x (by simp)

end OAI.NumberTheory.RankCircuits.Spectral
