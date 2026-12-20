module

public import OAI.NumberTheory.RankCircuits.Spindle.Nodes

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open Surface NumberField WPrism Real

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinEmb K p} {J : ℤ}

local notation "R" => Surface p (period K p)
local notation "T" => Over K R
local notation "G" => Gal(K/ℚ)
local notation "q" => (p.val : ℝ)

namespace Loom
variable (P : Loom v J)
local notation "U" => (Over.ofL K u : T)

open Module

variable (j : Shift J)

private def frame (x : G → T) := Matrix.of fun σ τ : G => P.eval (j,σ) (x τ)

private def spans (x : G → T) : Prop :=
  ∀ y : T, ∃ a : G → R, ∀ σ, P.eval (j,σ) y =
    ∑ τ, P.eval (j,σ) (x τ) * P.ζ j (a τ)

private lemma compare [DecidableEq G] {x : G → T} (hx : P.spans j x) (y : G → T) :
    ‖(P.frame j y).det‖ ≤ ‖(P.frame j x).det‖ := by
  choose a ha using fun τ => hx (y τ)
  let A := Matrix.of fun σ τ => a τ σ
  have e : P.frame j y = P.frame j x * (P.ζ j).mapMatrix A := by
    ext σ τ; rw [Matrix.mul_apply]; exact ha τ σ
  rw [e,Matrix.det_mul,norm_mul, ← RingHom.map_det]
  exact mul_le_of_le_one_right (norm_nonneg _) ((P.strand j).bound _)


private lemma volume_sq [DecidableEq G] {x : G → T} (hx : P.spans j x) :
    ‖(P.frame j x).det‖ ^ 2 = ‖(discr K : Cp p)‖ := by
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ G :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis (integralBasis K),
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank])
  let b := (RingOfIntegers.basis K).reindex e
  let y := fun τ => (Over.ofR R (b τ))
  have hy : P.spans j y := by
    intro z
    refine ⟨fun τ => Over.coord b τ z,fun σ => ?_⟩
    conv => lhs; rw [← Over.expand b z]
    simp [map_sum,y,mul_comm]
  have gram : (P.frame j y).transpose * P.frame j y =
      (algebraMap ℚ (Cp p)).mapMatrix
        (Algebra.traceMatrix ℚ (integralBasis K ∘ e.symm)) := by
    ext σ τ
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,frame,y,Matrix.of_apply,eval_ofR,
      ← map_mul, ← map_sum, ← trace_eq_sum_automorphisms]
    simp [b,Algebra.traceMatrix_apply,Algebra.traceForm_apply,integralBasis_apply]
  rw [le_antisymm (P.compare j hy x) (P.compare j hx y), ← norm_pow,
    sq]
  nth_rw 1 [← Matrix.det_transpose]
  rw [← Matrix.det_mul, gram, ← RingHom.map_det, ← Algebra.discr_def,
    Algebra.discr_reindex, ← coe_discr,map_intCast]


section
variable [LinearOrder Gal(K/ℚ)]

private def flag (s : Finset G) (σ : G) :=
  ∏ τ ∈ s with τ < σ, P.β (j,τ)

private lemma flag_expansion (s : Finset G) (y : T) :
    ∃ a : G → R, ∀ σ ∈ s, P.eval (j,σ) y =
      ∑ τ ∈ s, P.eval (j,σ) (P.flag j s τ) * P.ζ j (a τ) := by
  induction s using Finset.induction_on_min generalizing y with
  | empty => exact ⟨0,by simp⟩
  | insert h s lt ih =>
    have nh : h ∉ s := fun e => lt_irrefl _ (lt h e)
    obtain ⟨x,hx⟩ := P.eval_range (j,h) y
    obtain ⟨z,e⟩ : P.β (j,h) ∣ y - Over.ofL K x :=
      (P.beta_dvd ..).mpr (by simpa [sub_eq_zero] using hx.symm)
    obtain ⟨a,ha⟩ := ih z
    have f0 : P.flag j (insert h s) h = 1 := by
      rw [flag, Finset.filter_insert, ite_eq_right (lt_irrefl _),
        Finset.filter_false_of_mem (fun τ ht => (lt τ ht).not_gt), Finset.prod_empty]


    refine ⟨Function.update a h x, fun σ hσ => ?_⟩
    rw [Finset.sum_insert nh, f0,map_one,one_mul,Function.update_self,
      sub_eq_iff_eq_add.mp e, map_add,map_mul,eval_ofL,add_comm]
    apply congrArg (_ + ·)
    trans P.eval (j,σ) (P.β (j,h)) *
      ∑ τ ∈ s, P.eval (j,σ) (P.flag j s τ) * P.ζ j (a τ)
    · rcases Finset.mem_insert.mp hσ with rfl|hs
      · simp [P.eval_zero]
      · rw [ha σ hs]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ ht
    have f : P.flag j (insert h s) τ = P.β (j,h) * P.flag j s τ := by
      rw [flag,Finset.filter_insert,ite_eq_left (lt τ ht),Finset.prod_insert (by simp [nh]),flag]
    rw [f,map_mul,mul_assoc,Function.update_of_ne (lt τ ht).ne']

private lemma flag_discr :
    (P.ρ j ^ (∑ σ : G, ∑ τ : G with τ < σ, P.overlap (j,σ) (j,τ))) ^ 2 =
      ‖(discr K : Cp p)‖ := by
  have hx : P.spans j (P.flag j Finset.univ) := by
    intro y; simpa using P.flag_expansion j Finset.univ y
  rw [← P.volume_sq j hx, Matrix.det_of_isLowerTriangular, norm_prod,
    ← Finset.prod_pow_eq_pow_sum]


  · congr 1
    apply Finset.prod_congr rfl
    intro σ _
    rw [frame, Matrix.of_apply,flag,map_prod,norm_prod,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun τ h => (P.overlap_norm (fun e =>
      (Finset.mem_filter.mp h).2.ne' (congrArg Prod.snd e))).symm
  · intro σ τ h
    rw [frame,Matrix.of_apply,flag,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,h⟩)
      (P.eval_zero _)

end

lemma full_discr :
    P.ρ j ^ (∑ σ : G, ∑ τ : G, P.overlap (j,σ) (j,τ)) = ‖(discr K : Cp p)‖ := by
  let : LinearOrder G := LinearOrder.lift' (Fintype.equivFin G) (Fintype.equivFin G).injective
  rw [← P.flag_discr j,sq,← pow_add]
  congr 1
  simp only [Finset.sum_filter]
  conv => rhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rcases lt_trichotomy τ σ with h|rfl|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt,add_zero]
  · simp [P.overlap_self]
  · rw [ite_eq_left h, ite_eq_right h.not_gt,zero_add,P.overlap_symm]


lemma overlap_translate (σ τ ω : G) :
    P.overlap (j,σ) (j,τ) = P.overlap (j,σ * ω) (j,τ * ω) := by
  by_cases h : σ = τ
  · rw [h,P.overlap_self,P.overlap_self]
  apply (P.anti_ρ j).injective
  have h₁ := P.overlap_norm (show (j,σ) ≠ (j,τ) from fun e => h (congrArg Prod.snd e))
  have h₂ := P.overlap_norm (show (j,σ*ω) ≠ (j,τ*ω) from
    fun e => h (mul_right_cancel (congrArg Prod.snd e)))
  change _ = P.ρ j ^ _ at h₁ h₂
  beta_reduce
  rw [← h₁, ← h₂,P.eval_same_shift,P.eval_same_shift,mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

lemma overlap_sum (σ : G) :
    (∑ τ, (P.overlap (j,σ) (j,τ) : ℝ)) * P.μ = q ^ (-j.val) * diffLog K p := by
  have row (ω : G) : ∑ τ, P.overlap (j,ω) (j,τ) = ∑ τ, P.overlap (j,σ) (j,τ) := by
    refine Fintype.sum_equiv (Equiv.mulRight (ω⁻¹ * σ)) _ _ (fun τ => ?_)
    rw [P.overlap_translate j ω τ (ω⁻¹ * σ), mul_inv_cancel_left]
    rfl
  rw [diffLog, ← P.full_discr j, log_pow,P.log_ρ,Finset.sum_congr rfl (fun ω _ => row ω),
    Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    smul_eq_mul, Nat.cast_mul, Nat.cast_sum]


  have : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have := W.q_pos p
  field_simp

lemma overlap_inertia {σ : G} (h : σ ∈ padInertia v) (hne : σ ≠ 1) :
    P.k j ≤ P.overlap (j,σ) (j,1) := by
  have e := P.overlap_norm (show (j,σ) ≠ (j,1) from fun e => hne (congrArg Prod.snd e))
  rw [P.eval_same_shift,inv_one,mul_one] at e
  refine (P.anti_ρ j).le_iff_ge.mp ?_
  apply e.symm.le.trans
  rw [P.ρ_k]
  apply le_padRadius
  rw [map_sub,norm_sub_rev]
  exact (mem_padInertia ..).mp h _ (finEmb_norm_le_one _ _)

include P in
lemma ram_lb (h : ¬ Unram K p) : log q / 2 ≤ diffLog K p := by
  classical
  let j : Shift J := ⟨J,le_rfl⟩
  have hu : padE K p ≠ 1 := mt unram_iff_padE.mpr h
  have hp : 0 < padE K p := padE_pos
  let s := Finset.univ.filter (· ∈ padInertia v)
  have hs : s.card = padE K p := by
    rw [← card_padInertia v,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  have hc : padE K p ≤ 2 * (s.erase 1).card := by
    rw [Finset.card_erase_of_mem (by simp [s]),hs]; omega


  apply le_of_mul_le_mul_left _ (zpow_pos (W.q_pos p) (-j.val))
  rw [← P.overlap_sum j 1,← mul_div_assoc,← P.e_mul,
    div_le_iff₀' (by norm_num : (0:ℝ)<2),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ P.μ_pos.le
  norm_cast
  rw [e,mul_comm]
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← smul_eq_mul,← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ (s.erase 1)))
  apply Finset.sum_le_sum
  intro σ hσ
  obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hσ
  rw [P.overlap_symm]
  exact P.overlap_inertia _ (Finset.mem_filter.mp hs).2 hne

end Loom

end OAI.NumberTheory.RankCircuits.Spindle
