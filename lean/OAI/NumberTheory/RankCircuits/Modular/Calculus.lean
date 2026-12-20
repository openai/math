module

public import OAI.NumberTheory.RankCircuits.Modular.Approx

/-!
# Comparison as a tensor-compatible preorder

The right precision for composition can depend on the height allowed by
the left approximation. For products we reduce to a single spectator,
clearing denominators. For exact restriction, clear denominators on all
local maps, then dyadically undo a single scalar factor.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

open Filter

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

lemma card_words (X : Type*) [Fintype X] (n : ℕ) :
    Fintype.card (Fin n → X) ≤ 2 ^ (Fintype.card X * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

namespace Comparison

lemma get (h : Comparison L t M u) (b : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      Approx (b*n) (k*n) (n/c) (L.pow n) (tpow t n) (M.pow n) (tpow u n) := by
  obtain ⟨k,h⟩ := h (max b c) (lt_of_lt_of_le hc (le_max_right ..))
  exact ⟨k, h.mono fun _ a => a.mono (Nat.mul_le_mul_right _ (le_max_left ..)) le_rfl
    (Nat.div_le_div_left (le_max_right ..) hc)⟩

variable [Finite S]

lemma map [Finite S'] (h : Comparison L t M u) (a : S → S') :
    Comparison (L.map a) t (M.map a) u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite S'
  intro c hc
  obtain ⟨k,h⟩ := h c hc
  refine ⟨k * Fintype.card S, h.mono fun n hn => ?_⟩
  simpa only [Layout.pow, Layout.map_pi, mul_right_comm k n] using hn.map a

lemma of_pure [Finite Y] (u : Y → ℚ) {f : X × Y → ℚ}
    (hf : Pure k (L.prod M) f) :
    Comparison L (applyK f u) M u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  intro c _
  refine ⟨k, Eventually.of_forall fun n => ?_⟩
  have ha : ((L.pow n).prod (M.pow n)).Local ((L.prod M).pow n)
      (fun p i => (p.1 i, p.2 i)) :=
    fun _ _ _ h i => ⟨h.1 i,h.2 i⟩
  refine ⟨_, ((hf.pow n).pull ha).mix.mono le_rfl (Nat.zero_le _), fun x => ?_⟩
  simp only [tpow_apply, applyK_eq, Fintype.prod_sum, Finset.prod_mul_distrib, sub_self]
  exact Error.zero

variable [Nonempty S]

lemma trans [Finite Y] [Finite Z] (h : Comparison L t M u) (h' : Comparison M u N v) :
    Comparison L t N v := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  intro c hc
  have hc' : 0 < c*2 := by positivity
  obtain ⟨k,h⟩ := h.get (c+1) hc'
  obtain ⟨k',h'⟩ := h'.get (c+Fintype.card Y+k*Fintype.card S+2) hc'
  refine ⟨k+k'+Fintype.card Y, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h, h'] with n hn a a'
  exact Approx.trans_scale hn a a' (card_words Y n)

variable [Finite X]

private lemma scale_down (L : Layout S X) (t : X → ℚ)
    {a : ℚ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    Comparison L (fun x => t x * a) L t := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite X
  obtain ⟨k,hk⟩ := bound_exists t
  intro c _
  refine ⟨c+k, Eventually.of_forall fun n => ?_⟩
  obtain ⟨z,hz,e⟩ := Small.round_unit ((c+k)*n)
    (pow_nonneg h₀ n) (pow_le_one₀ h₀ h₁)
  let A := L.pow n
  refine ⟨_, ((Pure.const _ hz).mul (Pure.eq (A.local_fst A) (A.local_snd A))).mix.mono
    le_rfl (Nat.zero_le _), fun x => ?_⟩
  simp only [applyK_eq, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Fintype.sum_ite_eq,
    tpow_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm z, ← mul_sub]
  rw [add_mul] at e
  exact Error.of_abs (abs_mul_tiny (abs_tpow_bound hk x) e)

lemma of_res [Finite Y] (h : M.Res u L t) : Comparison L t M u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,loc,eg⟩ := hf.factor_all
  obtain ⟨d,hd,hw⟩ := Whole.clear (fun z : S × (Y × X) => g z.1 z.2)
  obtain ⟨k,hk⟩ := Small.exists_forall hw
  let D := (d : ℚ) ^ Fintype.card S
  have hD : 1 ≤ D := one_le_pow₀ (by exact_mod_cast hd)
  have pD : 0 < D := zero_lt_one.trans_le hD
  let f' (p : X × Y) := f p.swap * D
  have hf' : Pure k (L.prod M) f' := Pure.iff.mpr
    ⟨fun s p => g s p.swap * d,
      fun s _ _ h => congrArg₂ _ (loc s _ _ ⟨h.2,h.1⟩) rfl,
      fun s p => hk (s,p.swap),
      fun p => by simp only [f', D, eg, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ]⟩
  have eqt : t = fun x => applyK f' u x * D⁻¹ := by
    funext x
    rw [e, finsum_eq_sum_of_fintype, applyK_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp only [f', Prod.swap]
    rw [mul_comm _ (u y), ← mul_assoc, mul_inv_cancel_right₀ pD.ne']
  rw [eqt]
  exact trans (scale_down L _ (inv_nonneg.mpr pD.le) (inv_le_one_of_one_le₀ hD))
    (of_pure u hf')

lemma refl (L : Layout S X) (t : X → ℚ) : Comparison L t L t :=
  of_res (L.res_refl t)

lemma scalar (L : Layout S X) (t : X → ℚ) (d : ℚ) :
    Comparison L (fun x => t x * d) L t :=
  of_res (Layout.res_mul t (L.pure_const d))

lemma unscale (L : Layout S X) (t : X → ℚ) {d : ℚ} (hd : d ≠ 0) :
    Comparison L t L (fun x => t x * d) := by
  simpa only [mul_inv_cancel_right₀ hd] using scalar L (fun x => t x * d) d⁻¹

variable [Finite Y] [Finite Z]

lemma swap (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (u : Y → ℚ) :
    Comparison (L.prod M) (tmul t u) (M.prod L) (tmul u t) := by
  have e : tmul t u = fun p => tmul u t p.swap := funext fun _ => mul_comm ..
  rw [e]
  exact of_res (Layout.res_pull _ (fun _ _ _ h => ⟨h.2,h.1⟩))

omit [Nonempty S] [Finite X] in
private lemma spectator_small (h : Comparison L t M u) (N : Layout S Z)
    (hv : ∀ z, Small k (v z)) :
    Comparison (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  intro c hc
  obtain ⟨d,h⟩ := h.get (c+k) hc
  refine ⟨d, h.mono fun n hn => ?_⟩
  rw [add_mul] at hn
  refine (hn.spectator (N.pow n) (Small.pow_entries hv)).pull_eq
    (Equiv.arrowProdEquivProdArrow (Fin n) _ _)
    (fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩)
    (Equiv.arrowProdEquivProdArrow (Fin n) _ _)
    (fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩)
    (fun _ => Finset.prod_mul_distrib)
    (fun _ => Finset.prod_mul_distrib)

lemma spectator (h : Comparison L t M u) (N : Layout S Z) (v : Z → ℚ) :
    Comparison (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  obtain ⟨d,hd,hw⟩ := Whole.clear v
  obtain ⟨k,hk⟩ := Small.exists_forall hw
  refine (unscale _ _ (show (d : ℚ) ≠ 0 by positivity)).trans
    (trans ?_ (scalar _ _ d))
  simp only [tmul_apply, mul_assoc]
  exact h.spectator_small (v := fun z => v z * d) N hk

lemma spectator_left (h : Comparison L t M u) (N : Layout S Z) (v : Z → ℚ) :
    Comparison (N.prod L) (tmul v t) (N.prod M) (tmul v u) :=
  (swap _ _ _ _).trans ((h.spectator N v).trans (swap _ _ _ _))

lemma tmul {A : Type} [Finite A] {P : Layout S A} {w : A → ℚ}
    (h : Comparison L t M u) (h' : Comparison N v P w) :
    Comparison (L.prod N) (tmul t v) (M.prod P) (tmul u w) :=
  (h.spectator N v).trans (h'.spectator_left M u)

end Comparison
end OAI.NumberTheory.RankCircuits.Modular
