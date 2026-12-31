module

public import OAI.NumberTheory.Langlands.Near.Twist
public import Mathlib.GroupTheory.PGroup

/-!
# Finite p-groups and pro-p property of small twist groups
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc Filter Topology

/-- p-adic matrix fact used only for compact quotients. -/
class PulseLaw : Prop where
  converges (ℓ n : ℕ) [Fact ℓ.Prime] :
    ∀ᶠ a : Mat n ℚ_[ℓ] in 𝓝 1, Tendsto (fun j : ℕ => a ^ (ℓ^j)) atTop (𝓝 1)

variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Type} [Group H]

section
variable [TopologicalSpace H] [CompactSpace H]

def Beats (ℓ : ℕ) (H : Type) [Group H] [TopologicalSpace H] :=
  ∀ U : Levels H, IsPGroup ℓ (Cell U)
lemma beats [IsTopologicalGroup H] {p n : ℕ} [Fact p.Prime] {G : Subgroup (Gp p)}
    (T : Twist G ℓ n H)
    (h : ∀ k, Tendsto (fun j : ℕ => (T.rho k).val ^ (ℓ^j)) atTop (𝓝 1)) :
    Beats ℓ H := by
  intro U c
  obtain ⟨k,rfl⟩ := code_surj U c
  have e := T.cont.isClosedEmbedding (fun _ _ he => T.inj (Units.ext he))
  have l : Tendsto (fun j : ℕ => k ^ (ℓ^j)) atTop (𝓝 1) := by
    apply e.isEmbedding.tendsto_nhds_iff.mpr
    simpa [Function.comp_def] using h k
  have lim : Tendsto (fun j : ℕ => code U k ^ (ℓ^j)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_code U).tendsto _).comp l
  exact (lim.eventually (show ∀ᶠ x in 𝓝 (1 : Cell U), x = 1 by simp [nhds_discrete])).exists

end

structure Heart (ℓ : ℕ) (H Q : Type) [Group H] [Group Q] where
  d : H
  order : orderOf d = ℓ
  center : d ∈ Subgroup.center H
  π : H →* Q
  surj : Function.Surjective π
  ker (k) : π k = 1 ↔ ∃ n : ℕ, d ^ n = k

open Subgroup

lemma heart [Finite H] [Nontrivial H] (h : IsPGroup ℓ H) :
    ∃ Q : Type, ∃ _ : Group Q, Finite Q ∧ IsPGroup ℓ Q ∧
      Nat.card Q < Nat.card H ∧ Nonempty (Heart ℓ H Q) := by
  have := h.center_nontrivial
  obtain ⟨x, hx⟩ := exists_ne (1 : center H)
  obtain ⟨d, hd⟩ := exists_prime_orderOf_dvd_card' ℓ
    (((h.to_subgroup _).dvd_orderOf hx).trans (orderOf_dvd_natCard x))
  let K := zpowers (d : H)
  have order : orderOf (d:H) = ℓ := by rwa [orderOf_coe]
  have cen : K ≤ center H := zpowers_le.mpr d.property
  have : K.Normal := by
    constructor
    intro k hk g
    rw [show g*k=k*g from (mem_center_iff.mp (cen hk)) g, mul_inv_cancel_right]
    exact hk
  refine ⟨H ⧸ K, inferInstance, inferInstance, h.to_quotient _, ?_, ?_⟩
  · have card : Nat.card K = ℓ := (Nat.card_zpowers _).trans order
    rw [K.card_eq_card_quotient_mul_card_subgroup, card]
    exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out (p:=ℓ.Prime)).one_lt
  · refine ⟨⟨_, order, d.property, QuotientGroup.mk' K, QuotientGroup.mk'_surjective _, ?_⟩⟩
    intro k
    exact (QuotientGroup.eq_one_iff _).trans mem_powers_iff_mem_zpowers.symm

lemma has_character [Finite H] [Nontrivial H] (h : IsPGroup ℓ H)
    {A : Type} [Monoid A] (r : A) (hr : r ^ ℓ = 1) :
    ∃ χ : H →* A, (∀ k, χ k ^ ℓ = 1) ∧ r ∈ Set.range χ := by
  induction n : Nat.card H using Nat.strong_induction_on generalizing H with
  | h _ ih =>
    obtain ⟨Q,_,_,hq,lt,⟨s⟩⟩ := heart h
    cases subsingleton_or_nontrivial Q with
    | inr =>
      obtain ⟨χ,po,t,e⟩ := ih _ (lt.trans_eq n) hq rfl
      obtain ⟨k,rfl⟩ := s.surj t
      exact ⟨χ.comp s.π, fun _ => po _, k,e⟩
    | inl =>
      choose i e using fun k => (s.ker k).mp (Subsingleton.elim _ _)
      have desc (k m) (he : s.d ^ m = k) : r ^ i k = r ^ m := by
        have h := pow_eq_pow_iff_modEq.mp ((e k).trans he.symm)
        rw [s.order] at h
        rw [pow_eq_pow_mod (i k) hr, h, ← pow_eq_pow_mod m hr]
      let χ : H →* A := {
        toFun k := r ^ i k
        map_one' := (desc _ _ (pow_zero _)).trans (pow_zero _)
        map_mul' k t := by rw [← pow_add]; exact desc _ _ (by rw [pow_add,e,e]) }
      refine ⟨χ, ?_, s.d, (desc _ _ (pow_one _)).trans (pow_one _)⟩
      intro k; change (r ^ i k) ^ ℓ = 1
      rw [← pow_mul, mul_comm, pow_mul, hr, one_pow]

end OAI.NumberTheory.Langlands.Near
