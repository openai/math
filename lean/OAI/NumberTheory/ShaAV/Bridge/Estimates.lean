module

public import OAI.NumberTheory.ShaAV.Bridge.Protect
public import OAI.NumberTheory.ShaAV.Bridge.Branch
public import OAI.NumberTheory.ShaAV.SF.Switches
public import OAI.NumberTheory.ShaFiniteness.Twist.Approx
import OAI.NumberTheory.ShaFiniteness.Spec.Events
import OAI.NumberTheory.ShaFiniteness.Spec.Light
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Involvement cost and event probabilities

Adapted from `ShaFiniteness.Spec.{Light,Events}`. For the cost
bound it suffices to pay using the fields of horizontal points of
the terms used by **one** switch. For probabilities, no independence
is needed; ordinary success is very frequent both horizontally and
across branches, and intersection with a horizontal switch event
still has large enough mass.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Real
open scoped BigOperators

attribute [local instance] pads

variable {u : ParamV} {K : Amb} [NumberField K]

section Light

open scoped Classical
variable {F L : Amb} [NumberField F] [NumberField L] {q : Nat.Primes}
variable {X : Type*} [AddCommGroup X] {A : GAction F X} {θ : ℂ}

lemma Term.pay (t : Term A) (le : F ≤ K) (h : t.T.Defined L t.hor)
    (r : Ready u K θ L) (hq : Unram F q)
    {σ τ : Gal(K/ℚ)} (e : Pad q)
    (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    diffLog K q ≤ u.P ^ 111 * localDiff L e := by
  obtain ⟨_, g, hg, nf⟩ := t.movement le hq r.le h hi hne
  have hn : ¬Unram L q := fun hu => nf (Pads.unram_iff_inertia.mp hu e g hg)
  have lb : log q.val / 2 ≤ localDiff L e :=
    Ram.diff_lb ⟨Ram.mk L ⟨g, hg⟩, fun he => nf (Ram.mk_eq_one.mp he)⟩
  apply (r.protect q hn).2.trans
  money only [lb, q.property.two_le]

lemma light (t : u.Index → Term A) (le : F ≤ K)
    {ι : Type} [Finite ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (small : Nat.card ι ≤ u.d + 1)
    (r : ∀ i, Ready u K θ (L i))
    (h : ∀ j, ∃ i, (t j).T.Defined (L i) (t j).hor)
    (s : Finset Nat.Primes) (hs : ∀ q ∈ s, Unram F q) :
    (∑ q ∈ s, diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ (t i).z σ ≠ (t i).z τ then (1 : ℝ) else 0)
      ≤ u.P ^ Param.A := by
  letI := Fintype.ofFinite ι
  refine le_trans (b := ∑ q ∈ s, u.P ^ 111 * ∑ i, diffLog (L i) q) ?_ ?_
  · apply Finset.sum_le_sum
    intro q hq
    conv_rhs =>
      arg 2
      arg 2
      ext i
      rw [Ram.diffLog_avg_up _ (IntermediateField.inclusion (r i).le).toRingHom]
    rw [← Finset.expect_sum_comm, Finset.mul_expect, Finset.mul_expect]
    refine Finset.expect_le_expect fun w _ => ?_
    obtain ⟨e, rfl⟩ := padRes_surjective K q w
    change _ ≤ u.P ^ 111 * ∑ i, localDiff (L i) e
    have hP := pow_nonneg u.P_pos.le 111
    split
    · next hex =>
        rw [mul_one]
        obtain ⟨j, σ, τ, hi, hne⟩ := hex
        obtain ⟨i, hh⟩ := h j
        exact ((t j).pay le hh (r i) (hs q hq) e hi hne).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ => Ram.diff_nonneg (L i) e) (Finset.mem_univ i)) hP)
    · rw [mul_zero]
      exact mul_nonneg hP (Finset.sum_nonneg (fun _ _ => Ram.diff_nonneg _ _))
  · rw [← Finset.mul_sum, Finset.sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => (Spec.sum_diffLog_le _).trans (r i).disc))
      (pow_nonneg u.P_pos.le _)) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    money only [small]

end Light

open Spec (above)
open Seed (Often)

variable [IsGalois ℚ K] {B : ArenaV u K} {M : Type}

lemma event (S : SwitchV B M)
    (sh : FinEmb K B.p → M → u.Γ) (tag : VPlace K B.p → M → u.Γ)
    {f g : Pad B.p → Prop}
    (hf : Often K (1 - (u.P ^ 100)⁻¹) f)
    (hg : Often K u.f g)
    (h : ∀ (e : Pad B.p) (σ : Gal(K/ℚ)), f e → g e → f ((above σ).trans e) →
      S.CanShift (padRes K e) σ (tag (VPlace.mk (padRes K ((above σ).trans e))))
        (sh (padRes K e))) :
    ∃ ev, S.Realizes ev sh tag := by
  have ev : Often K (2 * u.P / u.X ^ 60)⁻¹ (fun e => f e ∧ g e) :=
    (Spec.both hf hg).imp (by rw [le_sub_iff_add_le]; money only) (fun _ => id)
  have ok : Often K (1 - 1/u.X) f :=
    hf.imp (sub_le_sub le_rfl (by money only)) (fun _ => id)
  obtain ⟨s, hs, hs'⟩ := ev
  refine ⟨s, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card, mul_comm]
    exact (inv_mul_le_iff₀ (by money only)).mp hs
  · intro w hw
    obtain ⟨e, rfl⟩ := padRes_surjective _ _ w
    obtain ⟨s', hs, hh⟩ := Spec.branches ok e
    exact ⟨s', hs, fun σ hσ => Spec.vertical_res e σ ▸
      h e σ (hs' e hw).1 (hs' e hw).2 (hh _ hσ)⟩

end SAV.Bridge
