module

public import OAI.NumberTheory.Langlands.OC.Mat.Tame
public import OAI.NumberTheory.Langlands.OC.Admission

/-!
# Local bounds and operations

Log size estimates lose no cost from summation along slots of polynomial size.
-/

public section

namespace OAI.NumberTheory.Langlands.OC

open Filter

theorem Scale.grows_K (s : Scale) : Tendsto s.K s.U atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp s.grows

theorem Scale.grows_cast_K (s : Scale) : Tendsto (fun i ↦ (s.K i : ℝ)) s.U atTop :=
  tendsto_natCast_atTop_atTop.comp s.grows_K

theorem Scale.eventually_le_exp (s : Scale) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in s.U, c ≤ Real.exp (a * s.K i) :=
  (Real.tendsto_exp_atTop.comp (s.grows_cast_K.const_mul_atTop ha)).eventually (eventually_ge_atTop c)

theorem Space.eventually_card_le_exp {s : Scale} (X : Space s) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in s.U, Fintype.card (X.basis i) ≤ Real.exp (a * s.K i) := by
  obtain ⟨c, hc⟩ := X.bound
  have h := ((Real.tendsto_exp_div_pow_atTop X.grade).comp
    (s.grows_cast_K.const_mul_atTop ha)).eventually (eventually_ge_atTop (c / a ^ X.grade))
  filter_upwards [hc, h] with i hi h'
  apply le_trans (show (Fintype.card (X.basis i) : ℝ) ≤ c * (s.K i : ℝ) ^ X.grade by exact_mod_cast hi)
  have hs : 0 < (s.K i : ℝ) := by exact_mod_cast s.K_pos i
  simp only [Function.comp_apply, mul_pow] at h'
  field_simp at h'
  exact h'

namespace Mat

variable {s : Scale} {X Y Z W : Space s} {R : Type} [SeminormedRing R]
variable {M N : Mat X Y R} {a b : ℝ}

theorem AtMost.mono (h : M.AtMost a) (hab : a ≤ b) : M.AtMost b :=
  fun r hr => h r (hab.trans_lt hr)

theorem AtMost.congr (h : M.AtMost a) (e : ∀ᶠ i in s.U, M i = N i) : N.AtMost a := by
  intro r hr
  filter_upwards [e, h r hr] with i hi h'
  rwa [← hi]

theorem AtMost.of_bounded (c : ℝ) (h : ∀ᶠ i in s.U, ∀ y x, ‖M i y x‖ ≤ c) :
    M.AtMost 0 := by
  intro r hr
  filter_upwards [h, s.eventually_le_exp c hr] with i h' h'' y x
  exact (h' y x).trans h''

theorem atMost_ofFn (f : ∀ i, X.basis i → Y.basis i) : (ofFn (R := R) f).AtMost 0 := by
  refine .of_bounded ‖(1 : R)‖ (.of_forall ?_)
  intro i y x
  rw [ofFn_apply]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem atMost_zero (c : ℝ) : (0 : Mat X Y R).AtMost c := by
  intro r _
  refine .of_forall fun i y x => ?_
  simp [Real.exp_nonneg]

theorem AtMost.transpose (h : M.AtMost a) : M.transpose.AtMost a := by
  intro r hr
  filter_upwards [h r hr] with i hi x y
  exact hi y x

theorem AtMost.neg (h : M.AtMost a) : (-M).AtMost a := by
  simpa only [AtMost, Pi.neg_apply, Matrix.neg_apply, norm_neg] using h

theorem AtMost.add (h : M.AtMost a) (h' : N.AtMost a) : (M + N).AtMost a := by
  intro r hr
  obtain ⟨r', h₁, h₂⟩ := exists_between hr
  filter_upwards [h r' h₁, h' r' h₁, s.eventually_le_exp 2 (sub_pos.mpr h₂)] with i hm hn hc y x
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (hm y x) (hn y x)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← add_mul, sub_add_cancel]

theorem AtMost.tensor {P : Mat Z W R} (h : M.AtMost a) (h' : P.AtMost b) :
    (M.tensor P).AtMost (a + b) := by
  intro r hr
  obtain ⟨r', h₁, h₂⟩ := exists_between (lt_sub_iff_add_lt.mpr hr)
  filter_upwards [h r' h₁, h' (r - r') (lt_sub_comm.mp h₂)] with i hm hp y x
  rw [tensor_apply]
  refine (norm_mul_le ..).trans ?_
  refine (mul_le_mul (hm ..) (hp ..) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← add_mul, add_sub_cancel]

theorem AtMost.seq {P : Mat Y Z R} (h : M.AtMost a) (h' : P.AtMost b) :
    (M.seq P).AtMost (a + b) := by
  intro r hr
  obtain ⟨r₁, h₁, h₂⟩ := exists_between (lt_sub_iff_add_lt.mpr hr)
  obtain ⟨r₂, h₃, h₄⟩ := exists_between (lt_sub_comm.mp h₂)
  have h₅ : 0 < r - (r₂ + r₁) := sub_pos.mpr (lt_sub_iff_add_lt.mp h₄)
  filter_upwards [h r₁ h₁, h' r₂ h₃, Y.eventually_card_le_exp h₅] with i hm hp hc z x
  rw [seq_apply, Matrix.mul_apply]
  refine (norm_sum_le_of_le _ (fun y _ => (norm_mul_le ..).trans
    (mul_le_mul (hp ..) (hm ..) (norm_nonneg _) (Real.exp_nonneg _)))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← add_mul r₂, ← add_mul, sub_add_cancel]

theorem tame_admission : Admission (s := s) (R := R) Tame where
  grade h := h.grade
  congr h e := by
    rcases h with ⟨g, c, h⟩
    exact ⟨g, c, h.congr e⟩
  zero g := ⟨g, 0, atMost_zero _⟩
  ofFn g _ := ⟨g, _, atMost_ofFn _⟩
  add h h' := by
    rcases h with ⟨g, c, h⟩
    rcases h' with ⟨_, d, h'⟩
    exact ⟨g, _, (h.mono (le_max_left ..)).add (h'.mono (le_max_right ..))⟩
  neg h := by
    rcases h with ⟨g, c, h⟩
    exact ⟨g, _, h.neg⟩
  transpose h := by
    rcases h with ⟨g, c, h⟩
    exact ⟨g.symm, _, h.transpose⟩
  seq h h' := by
    rcases h with ⟨g, c, h⟩
    rcases h' with ⟨g', d, h'⟩
    exact ⟨g.trans g', _, h.seq h'⟩
  tensor h h' := by
    rcases h with ⟨g, c, h⟩
    rcases h' with ⟨g', d, h'⟩
    exact ⟨congrArg₂ (· + ·) g g', _, h.tensor h'⟩

end Mat

end OAI.NumberTheory.Langlands.OC
