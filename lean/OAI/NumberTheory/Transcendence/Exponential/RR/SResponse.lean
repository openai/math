module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SCore
import OAI.NumberTheory.Transcendence.Exponential.RR.SPropagation

/-!
# Comparing responses

The section difference has high vanishing thanks to matching scalar
interpolation, and the numerical error in its transition law is controlled
in rank. This is the setting of the propagation estimate. The high
coefficients then give sensitivity directly.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox PowerSeries Filter Curves Kernel
open Real (exp log)
open scoped Kronecker Topology

variable {V H W U H₀ : Type}

section Amplify

variable [DecidableEq W]

lemma amp_apply (M : Matrix (V × H) (U × H₀) ℂ) (u v : W) (i j a b) :
    amplify W M ((u,i),a) ((v,j),b) = if u = v then M (i,a) (j,b) else 0 := by
  simp [amplify, one_apply]

lemma amp_hol {M : ℂ → Matrix (V × H) (U × H₀) ℂ} {z} (h : Hol z M) :
    Hol z (fun t => amplify W (M t)) := by
  rintro ⟨⟨u,i⟩,a⟩ ⟨⟨v,j⟩,b⟩
  simp only [amp_apply]
  split
  · exact h _ _
  · exact analyticAt_const

lemma amp_tc (M : ℂ → Matrix (V × H) (U × H₀) ℂ) (z k) :
    tc z k (fun t => amplify W (M t)) = amplify W (tc z k M) := by
  ext ⟨⟨u,i⟩,a⟩ ⟨⟨v,j⟩,b⟩
  by_cases h : u = v <;> simp [tc_apply, amp_apply, h]

lemma amp_selector [DecidableEq V] [DecidableEq H]
    {Q : Matrix (V × H) (V × H) ℂ} (h : FieldOn.Selector Q) :
    FieldOn.Selector (amplify W Q) := by
  rintro ⟨⟨u,i⟩,a⟩
  obtain ⟨⟨j,b⟩,hb⟩ := h (i,a)
  refine ⟨((u,j),b), ?_⟩
  rintro ⟨⟨v,k⟩,d⟩
  by_cases e : v = u
  · simp [amp_apply, e, hb]
  · simp [amp_apply, Ne.symm e, e]

end Amplify

section Change

variable [Fintype V] [Fintype H] [Fintype W] [Fintype U]

lemma change_hol (C : Coord W V ℂ) (D : Coord U H ℂ)
    {M : ℂ → Matrix V H ℂ} {z} (h : Hol z M) :
    Hol z (fun t => C.change D (M t)) :=
  ((Hol.const _).mul h).mul (.const _)

lemma change_tc (C : Coord W V ℂ) (D : Coord U H ℂ)
    {M : ℂ → Matrix V H ℂ} {z} (h : Hol z M) (k) :
    tc z k (fun t => C.change D (M t)) = C.change D (tc z k M) := by
  unfold Coord.change
  rw [tc_right ((Hol.const _).mul h), tc_left h]

lemma wide_apply (C : Coord W V ℂ) (M : Matrix (V × H) (V × U) ℂ) (i j a b) :
    (wide C _).change (wide C _) M (i,a) (j,b) =
      ∑ k, (∑ l, C.mat i l * M (l,a) (k,b)) * C.inv k j := by
  classical
  simp [Coord.change, wide_mat, wide_inv, Matrix.mul_apply, Fintype.sum_prod_type,
    one_apply]

end Change

variable [Fintype V] [DecidableEq V] [Fintype H]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] [Fintype H₀]
  {s : Scene} {P : ℝ} {F : Port V H ℂ} {F₀ : Port U H₀ ℂ}
  (C : Coord (W × U) V ℂ) (e : Extension P s F) (e₀ : Extension P s F₀) (n : ℕ)

def actual : FieldOn s.x ((W × U) × s.Block) ((W × U) × Fin n) :=
  fun p => (wide C _).change (wide C _) (e.wave n p)

def diff : FieldOn s.x ((W × U) × s.Block) ((W × U) × Fin n) :=
  fun p => actual C e n p - amplify W (e₀.wave n p)

lemma diff_tc (k : ℕ) :
    tc s.x k (FieldOn.start (diff C e e₀ n)) =
      (wide C _).change (wide C _) (tc s.x k (e.start n)) -
      amplify W (tc s.x k (e₀.start n)) := by
  change tc _ _ (fun z => (wide C _).change (wide C _) (e.start n z) -
    amplify W (e₀.start n z)) = _
  rw [tc_sub (change_hol _ _ (e.start_hol n)) (amp_hol (e₀.start_hol n)),
    change_tc _ _ (e.start_hol n), amp_tc]

lemma diff_high {m : ℕ} (k : Fin m) (i j) :
    tc s.x (n+k.val) (FieldOn.start (diff C e e₀ n)) (i,s.first) j =
      ((wide C _).change (wide C _) (F.rsp m n) - amplify W (F₀.rsp m n)) (i,k) j := by
  rcases i with ⟨u,i⟩
  rcases j with ⟨⟨v,j⟩,b⟩
  rw [diff_tc, Matrix.sub_apply, Matrix.sub_apply, amp_apply, amp_apply,
    wide_apply, wide_apply]
  simp only [Extension.start_high]

lemma diff_transition (γ : πpath s.x s.x) {y} (p : πpath s.x y) :
    diff C e e₀ n (γ.trans p) - amplify W (e₀.g γ) * diff C e e₀ n p =
      ((wide C _).change (wide C _) (e.g γ) - amplify W (e₀.g γ)) * actual C e n p := by
  unfold diff actual
  rw [Extension.wave_transition, Extension.wave_transition, amplify_mul,
    Coord.change_mul _ (wide C _), Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma diff_good {R Y ρ : ℝ} {c : ℕ} (hR : 1 ≤ R^c)
    (hV : Charge V P) (hs : Charge s.Block P)
    (hH : Charge H P) (hH₀ : Charge H₀ P)
    (hF : LightArch P R c F) (hF₀ : LightArch P R c F₀) (hd : F₀.d = F.d)
    (hC : C.Small (10*P))
    (hq : ∀ γ, FieldOn.Selector (e₀.g γ))
    (hr : ∀ γ, LowRank (ρ*s.weight γ)
      ((wide C _).change (wide C _) (e.g γ) - amplify W (e₀.g γ)))
    (hP : 1 ≤ P) (hY : P ≤ Y) (hn : n ≤ Y) (hy : (P+n) * R^c ≤ Y) :
    FieldOn.Good (diff C e e₀ n) P Y ρ n s.weight := by
  have ha : FieldOn.Regular (actual C e n) := fun p => change_hol _ _ (e.wave_hol n p)
  refine {
    reg := fun p => (ha p).sub (amp_hol (e₀.wave_hol n p))
    growth := ?_
    low := ?_
    links := fun γ => ⟨_, _, _, amp_selector (hq γ), hr γ, ha, diff_transition C e e₀ n γ⟩
  }
  · intro y p t b hp hb hdist
    have h1 := e.wave_small n hR hF hH hp.2 hp.1 hb hdist
    have h2 := e₀.wave_small n hR hF₀ hH₀ hp.2 hp.1 hb hdist
    have h3 := (hV.product (.fin hn)).mul
      ((hV.product hs).mul (wide_small _ hC).1 h1) (wide_small _ hC).2
    refine (h3.sub (amplify_small W h2)).mono ?_
    have := mul_le_mul_of_nonneg_left (Nat.floor_le hp.2) (Real.sqrt_nonneg (√P))
    rw [← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith
  · intro j hj
    rw [diff_tc, e.start_low n ⟨j,hj⟩, e₀.start_low n ⟨j,hj⟩,
      wide_dup, amplify_dup, hd, sub_self]

lemma diff_near {m : ℕ} {r Y : ℝ} (hn : n ≤ Y) (hm : m ≤ Y)
    {M : Gate (W × U) n ℂ} (hr : LowRank r (1-M))
    (ht : ∀ k : ℕ, k ≤ 2*Y →
      MatSmall (-Y) (tc s.x k (FieldOn.start (diff C e e₀ n)) * M)) :
    Near r (-Y) ((wide C _).change (wide C _) (F.rsp m n)) (amplify W (F₀.rsp m n)) := by
  let A := (wide C _).change (wide C _) (F.rsp m n) - amplify W (F₀.rsp m n)
  refine ⟨_, hr.mul_left A, ?_⟩
  change MatSmall _ (A - A * (1-M))
  rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  rintro ⟨i,k⟩ j
  have hk : ((n+k.val : ℕ) : ℝ) ≤ 2*Y := by
    rw [Nat.cast_add]
    linarith [show (k.val : ℝ) ≤ m from Nat.cast_le.mpr k.isLt.le]
  have h := ht _ hk (i,s.first) j
  rw [Matrix.mul_apply] at h ⊢
  simp only [diff_high] at h
  exact h

public theorem ResponseCore.assemblyStep : ResponseCore := by
  intro s
  let d := (Fintype.card s.Block : ℝ)
  have : Nonempty s.Block := ⟨s.first⟩
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Fintype.card_pos (α := s.Block)
  have hp : 0 < d := by linarith
  filter_upwards [FieldOn.propagate s.weight (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hd)]
    with k hk
  filter_upwards [hk, eventually_ge_atTop d] with P h hP
  intro R c hR V H W U H₀ _ _ _ _ _ _ _ _ hV hU hH hH₀ F F₀ hF hF₀ hd'
    C hC e e₀ τ hτ hq hr Y m n hY hm hn hy
  have hs : Charge s.Block P := Charge.of_le (by rwa [Nat.card_eq_fintype_card])
  let ρ := τ * Fintype.card V
  have hgood : FieldOn.Good (diff C e e₀ n) P Y ρ n s.weight := by
    refine diff_good C e e₀ n hR hV hs hH hH₀ hF hF₀ hd' hC hq ?_ (hd.trans hP) hY hn hy
    intro γ
    rw [LowRank, Coord.change, wide_mat, wide_inv]
    exact (hr γ).trans (by unfold ρ; exact le_of_eq (by ring))
  have hJ : Charge ((W × U) × Fin n) (2*Y) := (hU.product (.fin hn)).mono (by linarith)
  obtain ⟨M, hM, ht⟩ := h _ hY (show 0 ≤ ρ by unfold ρ; positivity) hn hJ hgood
  refine diff_near C e e₀ n hn hm (hM.mono ?_) ht
  rw [Fintype.card_prod, C.card, Nat.cast_mul]
  unfold ρ
  apply le_of_eq
  change d⁻¹ * √P * (Fintype.card V * d) + _ = _
  field_simp

end OAI.NumberTheory.Transcendence.Exponential.RR.S
