module

public import OAI.NumberTheory.Langlands.GM.Twin

/-!
# Integral pairing with coroots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


lemma Root.cor_integral (h : Diadem G) (ha : Root α) (w : Weight G) :
    ∃ k : ℤ, cor α w = k := by
  obtain ⟨p⟩ := ha.twin h
  let z : Ht G := (Real.pi * Complex.I) • cor α
  have hz : z α = 2 * Real.pi * Complex.I := by
    simp only [z, AddMonoidHom.smul_apply, cor_self ha.ne, smul_eq_mul]
    ring
  have ht : expTor z α = 1 := by rw [expTor_apply, hz, Complex.exp_two_pi_mul_I]
  have he : expTor z = expTor (reflectHt α z) :=
    torPoint_injective (mul_right_cancel ((p.comm_n ht).eq.trans (p.n_tor z)))
  have he' : Complex.exp (z w) = Complex.exp (reflectHt α z w) :=
    DFunLike.congr_fun he w
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he'
  rw [reflectHt, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hz, smul_eq_mul] at hk
  rw [AddMonoidHom.smul_apply, smul_eq_mul] at hk
  refine ⟨k,mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  linear_combination hk

lemma hook_exists (α : Weight G) :
    ∃ f : Weight G →+ ℤ, Diadem G → Root α → ∀ w, cor α w = f w := by
  by_cases h : Diadem G ∧ Root α
  · choose f hf using h.2.cor_integral h.1
    have h0 : f 0 = 0 := by simpa using (hf 0).symm
    have hadd x y : f (x+y) = f x + f y := by
      apply_fun ((↑) : ℤ → ℂ)
      · rw [Int.cast_add, ← hf, ← hf, ← hf, map_add]
      exact Int.cast_injective
    exact ⟨⟨⟨f,h0⟩,hadd⟩,fun _ _ => hf⟩
  exact ⟨0, fun a b => (h ⟨a,b⟩).elim⟩

def hook (α : Weight G) : Weight G →+ ℤ := (hook_exists α).choose

lemma Root.cor_eq (h : Diadem G) (ha : Root α) (w) : cor α w = hook α w :=
  (hook_exists α).choose_spec h ha w

lemma Root.hook_eq (h : Diadem G) (ha : Root α) (w) :
    (hook α w : ℚ) = (2 / wdot α α) * wdot α w := by
  have he := (ha.cor_eq h w).symm
  rw [cor, AddMonoidHom.smul_apply, htOf_apply, smul_eq_mul] at he
  exact_mod_cast he

lemma Root.hook_nonneg (h : Diadem G) (ha : Root α) (w) :
    0 ≤ hook α w ↔ 0 ≤ wdot α w := by
  have hp := div_pos (show (0:ℚ) < 2 by norm_num) (wdot_pos ha.ne)
  have : 0 ≤ hook α w ↔ 0 ≤ (hook α w : ℚ) := by norm_cast
  rw [this, ha.hook_eq h, mul_nonneg_iff_of_pos_left hp]

lemma Root.exp_reflect (h : Diadem G) (ha : Root α) (z : Ht G) (w) :
    expTor (reflectHt α z) w = expTor z w / expTor z α ^ hook α w := by
  simp only [expTor_apply, reflectHt, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
    smul_eq_mul, ha.cor_eq h]
  rw [Complex.exp_sub, ← Complex.exp_int_mul, mul_comm (z α)]

/-- Slide a torus parameter left through the n-factor. -/
lemma Twin.slide (h : Diadem G) (ha : Root α) (p : Twin α) (t : Tor G) :
    ∃ t', p.n * torPoint t = torPoint t' * p.n ∧
      ∀ w, t' w = t w / t α ^ hook α w := by
  obtain ⟨z,rfl⟩ := expTor_surjective t
  exact ⟨_,p.n_tor z,ha.exp_reflect h z⟩

lemma Twin.slide_right (h : Diadem G) (ha : Root α) (p : Twin α) (t : Tor G) :
    ∃ t', torPoint t * p.n = p.n * torPoint t' ∧
      ∀ w, t' w = t w / t α ^ hook α w := by
  obtain ⟨z,rfl⟩ := expTor_surjective t
  exact ⟨_,by rw [p.n_tor, reflect_invol ha.ne],ha.exp_reflect h z⟩
