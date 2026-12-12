module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Finite
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Spec

import OAI.NumberTheory.Transcendence.Exponential.Transfer.Continuation
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Transfer through a finite prime

Follow the dual proof strategy of `ArchProof`. Take smaller multiplicity,
so that the separator vanishes in *arbitrary* directions at any discounted
ticket. Proceed:

* At densely many specializations along the chart, chosen arithmetically,
  use approximations at many archimedean embeddings to propagate vanishing.
* By algebraic continuation, this gives vanishing along the chart, in
  particular at the points used for finite-prime approximation.
* Hence vanishing at T, using many finite-prime embeddings.
* Hence vanishing at the target, using the archimedean reference.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Dual Arith

namespace FinitePrime

variable {C : Chart} {R δ ρ H M : ℝ} {X : Target}
    {B g P Q A F m : ℝ}


lemma propagate (S : Separator X F)
    {a : X.Index → qbar} {θ θ' : ℝ} (hθ : θ ≤ θ')
    (p : Option Nat.Primes) (hQ : 0 ≤ Q)
    (hc : 2*F + 4 + affineHeight a < (θ'-θ)*(ρ*Q/2))
    (h : Many p ρ fun σ => ∃ U, Close Q (σ ∘ a) U ∧ ∀ w, PairVanishes S.f θ' U w)
    (v : X.Index → qbar) (hv : ∀ i, IsOfFinOrder (v i)) :
    PairVanishes S.f θ a v := by
  apply S.step p ρ hQ hθ
  · exact lt_of_le_of_lt (add_le_add le_rfl
      (add_le_of_nonpos_right (height_roots hv))) hc
  · refine h.mono le_rfl ?_
    rintro σ ⟨U, hU, hw⟩
    exact ⟨U, hU, fun _ => hw _⟩

lemma transfer
    (hs : Sheets.Law C R δ ρ H) (hmass : C.HeightLaw H M)
    (p : ℕ) [hp : Fact p.Prime]
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 < A) (hm : 0 ≤ m)
    (S : Separator X F)
    (hv : ∀ U, Ticket X B (X.cost-g) U → ∀ w, PairVanishes S.f (3*m) U w)
    (h1 : 2*F + 4 + (Q*B + P*M) < m*(ρ*(A/2)/2))
    (h2 : 2*F + 4 + P*B < m*(B⁻¹*Q/2))
    (h3 : 2*F + 4 < m*(P^(1/5:ℝ)/2))
    {T : X.Index → qbar} (hT : affineHeight T ≤ P*B)
    (href : Direct X P T)
    (h : FiniteSavings p C R δ X B g P Q A T) :
    False := by
  apply S.not_vanish (θ := 0) le_rfl
  obtain ⟨τ, hτ⟩ := href
  refine S.at_reference (Y := X.Y) (by positivity) hτ hm ?_ (fun _ => ?_)
  · rw [sub_zero]
    exact lt_of_le_of_lt (add_le_of_nonpos_right (target_height X)) h3
  refine extend_all τ ?_ _
  refine propagate S (show m ≤ 2*m by linarith only [hm]) (some ⟨p, hp.out⟩) hQ
    (ρ := B⁻¹) ?_ ?_
  · rw [show 2*m - m = m by ring]
    exact lt_of_le_of_lt (add_le_add le_rfl hT) h2
  unfold FiniteSavings at h
  refine (Proportion.many (p := some ⟨p, hp.out⟩) h).mono le_rfl ?_
  rintro σ ⟨G, hf, x, y, hxy, hclose⟩
  have hd := hs _ _ _ _ _ hf.2.2 _ (half_lt_self hA)
  refine ⟨_, hclose, C.continue_dot hd (fun _ ha => ha.1) G ?_ σ x y hxy⟩
  intro a ha b hb
  refine propagate S (show 2*m ≤ 3*m by linarith only [hm]) none (ρ := ρ)
    (half_pos hA).le ?_ ?_
  · rw [show 3*m - 2*m = m by ring]
    exact lt_of_le_of_lt (add_le_add le_rfl
      (hmass _ _ _ _ _ _ _ _ _ hP hf a ha.2.1 b hb)) h1
  · refine (ha.2.2 b hb).mono le_rfl ?_
    rintro _ ⟨U, ht, hu⟩
    exact ⟨U, hu, hv U ht⟩

end FinitePrime

public theorem FinitePrime.assemblyStep [Flat.Laws] : FinitePrime := by
  intro p hp C R δ hδ J P g Q D hJ hP hg hQ
  obtain ⟨ρ, H, hρ, hs⟩ := Sheets.law C R hδ
  obtain ⟨M, hM, hmass⟩ := C.height_law H
  have he : ∀ᶠ n in atTop,
      let B := J n ^ D
      let A := Q n * J n ^ (10^4 * (D+1))
      let L := J n ^ (D+1)
      let F := L ^ 20
      let m := (L ^ 10)⁻¹
      B⁻¹ ≤ g n →
      0 ≤ P n ∧ 0 ≤ Q n ∧ 0 < A ∧ 0 ≤ m ∧
      1000 ≤ L ∧ B ≤ L ∧ L⁻¹ ≤ g n ∧ g n ≤ 1 ∧
      3*m ≤ 1/2 ∧ 2*(3*L)*(3*m) + 400*√(3*m) ≤ g n/2 ∧
      2*F + 4 + (Q n * B + P n * M) < m*(ρ*(A/2)/2) ∧
      2*F + 4 + P n * B < m*(B⁻¹*Q n/2) ∧
      2*F + 4 < m*((P n)^(1/5:ℝ)/2) := by
    scl only [hJ, hP (1000*(D+1)), hg, hQ (1000*(D+1)), hρ, hM]

  filter_upwards [he] with n hn
  dsimp only
  intro hB X hX T hT href h
  obtain ⟨hP', hQ', hA, hm, hL, hBL, hlo, hhi, hθ, hr, h1, h2, h3⟩ := hn hB
  have hX' : Format X (J n ^ (D+1)) := ⟨hX.1, hX.2.trans hBL⟩
  obtain ⟨S, hv⟩ := exists_separator hL hX' hlo hhi (by linarith only [hL])
    (by linarith only [hL]) (mul_nonneg (by norm_num) hm) hθ hr
  refine FinitePrime.transfer hs hmass p hP' hQ' hA hm S ?_ h1 h2 h3 hT href h
  intro U ht w
  exact hv U w (ht.pass.mono hBL le_rfl)
    ((Pass.any hX' w).mono (by linarith only [hL]) le_rfl)

end OAI.NumberTheory.Transcendence.Exponential.Transfer
