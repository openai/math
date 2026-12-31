module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Envelope
import OAI.NumberTheory.Langlands.Tensor.Branching.Deck.Expand

/-!
# Crude addition bound for the envelope

The expansion has an error proportional to deck sparsity,
including costs for a spectator. The remaining crude cost is
independent of the spectator.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir

open Classical Finset Deck

variable {X K : Type} [Field K]
  {a : Atlas X} {τ : Tariff K} (s : Reservoir a τ)

section
variable {j : a.J} (d : Deck (a.I j))

private theorem width_le {q} (hq : s.admits j q) (T : Finset X) :
    q.width τ (folded (a.f j) T) ≤ Fintype.card (a.I j) * ∑ x ∈ T, a.radius x := by
  let e : Option (a.I j × T) → a.Y j :=
    fun v => Option.elim v (a.f j).origin (fun t => (a.f j).atSite t.1 t.2)
  have ei : folded (a.f j) T = univ.image e := by
    ext
    simp [folded,e,Option.exists,eq_comm]
  rw [ei]
  refine ((s.law hq).width_image_le _ (fun _ => (a.f j).origin) e).trans ?_
  rw [image_const univ_nonempty,(s.law hq).width_singleton, Fintype.sum_option]
  simp only [e,Option.elim_none, Option.elim_some,(s.law hq).gap_self,zero_add]
  rw [Fintype.sum_prod_type,← nsmul_eq_mul, ←card_univ, ←sum_const, ←sum_attach T]
  exact sum_le_sum fun i _ => sum_le_sum fun x _ => s.bound hq i x

private theorem width_log {q} (hq : s.admits j q) (T : Finset X) :
    q.width τ (folded (a.f j) T) * Real.log (Nat.card d.Slice) ≤
      2 * (∑ x ∈ T, a.radius x) * d.err := by
  refine (mul_le_mul_of_nonneg_right (s.width_le hq T)
    (Real.log_nonneg (by exact_mod_cast Nat.card_pos))).trans ?_
  simp only [Slice,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,←pow_two,Real.log_pow]
  unfold err
  have hr : 0 ≤ ∑ x ∈ T, a.radius x := sum_nonneg (fun x _ => s.radius_nonneg x)
  have hl : 0 ≤ Real.log (Fintype.card d.Letter) := Real.log_nonneg
    (by exact_mod_cast Fintype.card_pos)
  push_cast
  nlinarith

variable {d} {z : d.Slice} (l : {l // d.Valid z l})

private theorem mass_cut :
    (cut l true).mass + (cut l false).mass = d.mass := by
  have h : ∑ b, ∑ _ : (cut l b).P, (1 : ℝ) = ∑ _ : d.P, (1:ℝ) :=
    Fintype.sum_fiberwise (d.mask z.1) (fun _ => 1)
  simpa [Deck.mass] using h

private theorem err_cut (b : Bool) : (cut l b).err ≤ d.err := by
  unfold err
  exact add_le_add (Real.log_le_log
    (by exact_mod_cast Fintype.card_pos)
    (Nat.cast_le.mpr (Fintype.card_subtype_le _))) le_rfl

end

private theorem rate_add {α : Type} [Finite α]
    (A : Format X α) (t : Bool → α → K)
    (S : Finset X) (ha : A.On S) (z : Test X K) {r : ℝ}
    (ht : s.Rate (Test.mk A (t true) * z) r)
    (hf : s.Rate (Test.mk A (t false) * z) r) :
    s.Rate (Test.mk A (t true + t false) * z)
      (r + ∑ x ∈ S, a.radius x * Real.log 2) := by
  induction z using Test.ind with | _ B v =>
  obtain ⟨C,hC,h⟩ := ht
  obtain ⟨D,hD,k⟩ := hf
  let T := (A.prod B).support
  have hr : 0 ≤ ∑ x ∈ T, a.radius x := sum_nonneg (fun x _ => s.radius_nonneg x)
  refine ⟨C+D+2*(∑ x ∈ T, a.radius x), by positivity, fun j d q hq => ?_⟩
  refine (expand_le _ S A B t v (s.law hq) s.na ha (A.prod B).on_support
    (c:=↑(d.mass*r+(C+D)*d.err)) (fun w l => ?_)).trans ?_

  · rw [Fintype.sum_bool]
    refine (add_le_add (h j _ q hq) (k j _ q hq)).trans ?_
    rw [←WithBot.coe_add, WithBot.coe_le_coe, ← mass_cut l]
    linear_combination C * err_cut l true + D * err_cut l false
  · have b : (∑ p, ∑ x ∈ S, q.gap τ (a.f j).origin (d.site (a.f j) p x) * Real.log 2) ≤
        d.mass * ∑ x ∈ S, a.radius x * Real.log 2 := by
      rw [Deck.mass,←nsmul_eq_mul,←card_univ,←sum_const]
      exact sum_le_sum fun _ _ => sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (s.bound hq _ x) (Real.log_nonneg (by norm_num))
    rw [←WithBot.coe_add,←WithBot.coe_add,WithBot.coe_le_coe]
    linear_combination b + s.width_log d hq T

public theorem gauge :
    s.env.Gauge τ (fun S => ∑ x ∈ S, a.radius x * Real.log 2) where
  toMatrixLaw := s.matrix
  unit := s.env_one
  crude S _ A ha t u z := by
    refine le_add_real fun r h => Rate.env_le ?_
    exact s.rate_add A (cond · t u) S ha z
      (s.rate_of_lt (max_lt_iff.mp h).1) (s.rate_of_lt (max_lt_iff.mp h).2)

end OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir
