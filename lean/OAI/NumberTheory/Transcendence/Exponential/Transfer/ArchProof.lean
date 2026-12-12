module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Arch
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Spec

import OAI.NumberTheory.Transcendence.Exponential.Transfer.Separator
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Archimedean transfer via a dual separator
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Dual Arith

/-!
## Pointwise argument

We run the following path of a dual separator, borrowing the
truncation/multiplicity argument of EP on the dual side.

Use multiplicity 3 m, m a small constant times g². The separator
vanishes to high order on discounted ticket values, along
directions costing only constant extra. Saving embeddings imply
vanishing at T in all directions X+tY (interpolate from roots
of unity). The special embedding approximation then yields
vanishing at Y in direction X. The 2-adic congruence then yields
vanishing at X. Each step spends m.
-/

section

variable {X : Target} {b g H ρ Q : ℝ} {T : X.Index → qbar}

/-- Vanishing at T along X+tY. -/
lemma saving_step [Flat.Laws]
    (hb : 0 ≤ b) (hw : width X.support ≤ 3)
    (hT : Model X b g H ρ Q T) (hQ : 0 ≤ Q)
    {Y : X.Index → ℤ} (hy : Pass X b (X.cost+1) (cast ℂ Y))
    (hyh : affineHeight (cast qbar Y) ≤ H)
    {B F m : ℝ} (hB : b+2 ≤ B) (S : Separator X F) (hm : 0 ≤ m)
    (hv : ∀ u v, Pass X B (X.cost-g) u → Pass X B (X.cost+10) v →
      PairVanishes S.f (3*m) u v)
    (hc : 2*F + 5 + 2*H < m * (ρ*Q/2))
    (σ : qbar →+* ℂ) (t : ℂ) :
    PairVanishes S.f (2*m) (σ ∘ T) (cast ℂ X.Y + t • cast ℂ Y) := by
  refine extend_line σ (fun z hz => ?_) _
  have hyz : affineHeight (z • cast qbar Y) ≤ H := by
    let Z : X.Index → qbar := fun _ => z
    apply (affineHeight_mul_le (Set.finite_range Z) (Set.finite_range _)).trans
    linarith [height_roots (x := Z) (fun _ => hz)]
  apply S.step none ρ hQ (show 2*m ≤ 3*m by linarith)
  · rw [show 3*m - 2*m = m by ring]
    simp only [Pi.add_def]
    linarith [hT.1, affineHeight_add_le (Set.finite_range (cast qbar X.Y))
      (Set.finite_range (z • cast qbar Y)), target_height X, Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  refine hT.2.2.many.mono le_rfl ?_

  rintro (τ : qbar →+* ℂ) ⟨U, hU, hclose⟩
  refine ⟨U, hclose, fun a => hv _ _ (hU.pass.mono (by linarith) le_rfl) ?_⟩
  have hpx : Pass X b (X.cost+1) (cast ℂ X.Y) :=
    (Pass.target X).mono hb (by linarith)
  have hpxy := Pass.add hw hpx (hy.smul (τ z))
  rw [show τ ∘ (cast qbar X.Y + z • cast qbar Y) =
      cast ℂ X.Y + τ z • cast ℂ Y by funext i; simp [cast]]
  exact (Pass.add hw hpxy (((hT.2.1 τ).pass.smul a).mono (by linarith) (by linarith))).mono
    (by linarith) (by linarith)

lemma prices {B P : ℝ}
    (hB : 10^30 ≤ B) (hg : B⁻¹ ≤ g) (hg' : g ≤ (10^30)⁻¹)
    (hP : B^1000 ≤ P) (hH : P ≤ H) (hρ : 0 < ρ) (hQ : H/g^4 ≤ 2*ρ*Q) :
    let m := g^2 / 10^20
    let F := B^20
    0 ≤ P ∧ 0 ≤ g ∧ 0 ≤ Q ∧
    3*m ≤ 1/2 ∧ 2*10*(3*m) + 400*√(3*m) ≤ g/2 ∧
    2*F + 5 + 2*H < m*(ρ*Q/2) ∧
    2*F + 4 < m*(P^(1/5:ℝ)/2) ∧
    2*F + 4 < m*(⌊P^(1/10:ℝ)⌋₊ / 2) ∧
    (∀ H₀, P ≤ H₀ → 2*F + 4 + H₀ < m*(H₀/g^4/2)) := by
  scl


lemma impossible [Flat.Laws] {B P : ℝ}
    (hb : 0 ≤ b) (hb' : b+2 ≤ B)
    (hB : 10^30 ≤ B) (hg : B⁻¹ ≤ g) (hg' : g ≤ (10^30)⁻¹)
    (hP : B^1000 ≤ P) (hH : P ≤ H) (hρ : 0 < ρ) (hQ : H/g^4 ≤ 2*ρ*Q)
    (hX : Format X b) (hT : Model X b g H ρ Q T)
    (href : Direct X P T ∨ ∃ H₀ ∈ Set.Icc P H, Congruent X b g P H₀ T) : False := by
  let m := g^2 / 10^20
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨hp0, hg0, hq0, hm', hr, c1, cdir, c3, c2⟩ := prices hB hg hg' hP hH hρ hQ
  have hXB : Format X B := ⟨hX.1, hX.2.trans (by linarith only [hb'])⟩
  obtain ⟨S, hv⟩ := exists_separator (θ := 3*m)
    (by linarith only [hB]) hXB hg (by linarith only [hg']) (by norm_num)
    (by linarith only [hB]) (by positivity) hm' hr
  have hmm : m ≤ 2*m := by linarith only [hm]
  rcases href with ⟨σ, hσ⟩ | ⟨H₀, ⟨hp, hh⟩, Y, hy, hd, hn, σ, hσ⟩
  · have hy : Pass X b (X.cost+1) (cast ℂ X.Y) :=
      (Pass.target X).mono hb (le_add_of_nonneg_right zero_le_one)
    have hvan := saving_step hb hX.1 hT hq0 hy ((target_height X).trans (hp0.trans hH))
      hb' S hm hv c1 σ
    apply S.not_vanish hm
    refine S.at_reference (Y := X.Y) (by positivity) hσ hmm ?_ hvan
    rw [show 2*m - m = m by ring]
    exact lt_of_le_of_lt (add_le_of_nonpos_right (target_height X)) cdir
  · have hh0 := hp0.trans hp
    have hyh := height_cast hh0 hn
    have hvan := saving_step (Y := Y) hb hX.1 hT hq0 hy.pass (hyh.trans hh) hb' S hm hv c1 σ
    refine S.congruence hd ?_ hm c3
    refine S.at_reference (by positivity) hσ hmm ?_ hvan
    rw [show 2*m - m = m by ring]
    exact lt_of_le_of_lt (add_le_add le_rfl hyh) (c2 H₀ hp)

end

public theorem Archimedean.assemblyStep [Flat.Laws] : Archimedean := by
  intro J P g D hJ hP hg
  have he : ∀ᶠ n in atTop,
      let B := J n ^ (D+1)
      let b := J n ^ D
      0 ≤ b ∧ b+2 ≤ B ∧ 10^30 ≤ B ∧ B⁻¹ ≤ b⁻¹ ∧ g n ≤ (10^30)⁻¹ ∧ B^1000 ≤ P n := by
    scl only [hJ, hg, hP ((D+1)*1000)]
  filter_upwards [he] with n hn
  obtain ⟨hb, hb', hB, hg', hg'', hp⟩ := hn
  dsimp only
  intro hbg H ρ Q hH hρ hQ X hX T hT href
  exact impossible hb hb' hB (hg'.trans hbg) hg'' hp hH (by positivity)
    (by rw [mul_div_cancel₀ ρ (by norm_num : (2:ℝ) ≠ 0)]; exact hQ) hX hT href

public theorem Diagonal.assemblyStep [Flat.Laws] : Diagonal := by
  intro P s D ρ hP hs hρ
  have he : ∀ᶠ n in atTop,
      let L := Real.logb 2 (P n)
      let b := L ^ D
      let g := (s n ^ 52)⁻¹
      let H := s n ^ 5 * (P n * L)
      let Q := s n ^ 300 * (P n * L)
      let H₀ := P n * Real.sqrt L
      let B := L ^ (D+60)
      s n ≤ L →
      0 ≤ b ∧ b+2 ≤ B ∧ 10^30 ≤ B ∧ B⁻¹ ≤ g ∧ g ≤ (10^30)⁻¹ ∧
      B^1000 ≤ P n ∧ P n ≤ H₀ ∧ H₀ ≤ H ∧ H/g^4 ≤ 2*ρ*Q := by
    scl
  filter_upwards [he] with n hn
  dsimp only
  intro hsL X hX T hT href
  obtain ⟨hb, hb', hB, hg, hg', hp, hh0, hh, hQ⟩ := hn hsL
  exact impossible hb hb' hB hg hg' hp (hh0.trans hh) hρ hQ hX hT (.inr ⟨_, ⟨hh0, hh⟩, href⟩)

end OAI.NumberTheory.Transcendence.Exponential.Transfer
