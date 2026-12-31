module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMGeometry
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos.Noise
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Neg.NegativeProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos.PositiveProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice.LatticeKit

/-! # CM mesh geometry (closure) -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Filter

private lemma exists_quiet (r : ℕ) :
    ∀ᶠ L in atTop, ∃ K : YKit r, K.Good L ∧ K.Quiet L := by
  have h (x : ℝ) := Real.tendsto_exp_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [h 10, h (2*r)] with L hL hr
  have : Tall L := ⟨hL⟩
  have hf : Lattice.Fits L r := le_trans hr (cost_one L).ge
  exact ⟨_, Lattice.good hf, Lattice.quiet hf⟩

theorem cmGeometry : CMGeometry where
  mesh r d := by
    have h (x : ℝ) := Real.tendsto_exp_atTop.eventually (eventually_ge_atTop x)
    filter_upwards [exists_quiet r, h r, h d, h 10] with L hK hr hd hL
    obtain ⟨K, hg, hq⟩ := hK
    have : Tall L := ⟨hL⟩
    refine ⟨K, hg, ?_, ?_, ?_⟩
    · intro N n J s hp
      obtain ⟨B,hb⟩ := Neg.exists_binFine (L := L) s.bigN hp
      refine ⟨B,hb.card, ?_⟩
      intro ω hω γ hγ
      have : Huge L n := ⟨s.bign⟩
      have : Huge L N := ⟨s.bigN⟩
      apply Neg.estimates hr hq hd s.small hb hω
      intro j
      rw [BD, Real.norm_eq_abs, abs_mul, Nat.abs_cast, cost_neg L 100]
      exact hγ j
    · intro N n J s ω hω θ hθ
      have : Huge L n := ⟨s.bign⟩
      apply Pos.estimates (hg.fine s.bign) hd hr hω
      intro j
      rw [BD, Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast,
        div_le_iff₀ (huge_pos L n), mul_comm (cost _ _), cost_neg L 100, ← div_eq_mul_inv]
      exact hθ j
    · exact fun hN hJ => Pos.exists_good_noise hN hd hJ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
