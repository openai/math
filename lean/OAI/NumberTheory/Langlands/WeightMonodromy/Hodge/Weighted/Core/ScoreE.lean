module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Score
public import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# Slips from a codec

Use two (possibly different) prefix depths. For multiplier of bounded
denominator, if the target prefix is sufficiently deeper than the source
as compared to height, carry cost is bounded by a constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.NumberField Real

namespace Core

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

/-- Codec for the core number field. -/
structure Shelf (c : Core p) where
  codec : Codec c.E c.K
  emb : codec.emb = c.i

theorem shelf (c : Core p) : Nonempty (Shelf c) := by
  obtain ⟨k,h⟩ := Codec.exists_codec _ c.dense
  exact ⟨⟨k,h⟩⟩

namespace Shelf

variable {c : Core p} (s : Shelf c) {b k l : ℕ}

lemma reads (x : 𝓞 c.E) : (c.decoder c.emb b).reads x (s.codec.red b x) :=
  ⟨s.codec.int x, c.near_of_eq (by rw [Codec.coe_int,s.emb]; rfl), rfl⟩

def printSlip (h : k ≤ b) :
    (c.decoder c.emb b).plain.Print (Word.reduce h).toAddMonoidHom where
  put := s.codec.shift b
  trim_put u := (s.codec.reduce_red h _).trans (s.codec.red_τ u)
  put_zero := s.codec.shift_zero
  bound := s.codec.C * s.codec.base ^ k
  gap := s.codec.base ^ k / 2
  pos := by have := s.codec.base_pos; positivity
  written u := by
    have hτ := s.codec.house_τ u
    refine ⟨s.codec.τ u,0,s.reads _,?_,trivial,hτ,?_⟩
    · exact (c.decoder c.emb b).cell_zero ⊥
    · change house (0 : c.E) ≤ _
      rw [show house (0 : c.E) = 0 by simp [house]]
      exact (house_nonneg _).trans hτ
  space := by
    rintro x _ ⟨w,hw,r⟩ _ _ short _
    have e := (c.decoder c.emb b).single r (s.reads x)
    have z : s.codec.red k x = 0 := by rw [← s.codec.reduce_red h, ← e]; exact hw
    by_contra ne
    have high := s.codec.spacing z ne
    linarith only [short,high,pow_pos s.codec.base_pos k]

def slip (h : k ≤ b) := (s.printSlip h).slip

def C : ℝ := max 1 (2*s.codec.C)

lemma print_ok (h : k ≤ b) :
    (s.printSlip h).bound ≤ s.C * (s.printSlip h).gap := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (s.printSlip h).pos.le)
  change s.codec.C * s.codec.base ^ k ≤ 2 * s.codec.C * (s.codec.base ^ k / 2)
  exact le_of_eq (by ring)

variable [WeilHeightFacts] {a : c.E} {u : integers c.K}

theorem cost (le : k ≤ b) (h : c.emb a = c.j u) :
    (s.slip le).cost (s.slip le) u ≤
      4 * Module.finrank ℚ c.E * (log (24*s.C) + weilHeight a) :=
  Pad.charge_height (s.printSlip le) (Decoder.stamp_plain _ (c.near_of_eq h).lifts)
    (le_max_left ..) (s.print_ok le)

def budget (I : Ideal (𝓞 c.E)) : ℝ :=
  4 * (Module.finrank ℚ c.E * log (24*s.C) + log I.absNorm)

theorem cost_deep (le : k ≤ b) (le' : l ≤ b) (h : c.emb a = c.j u)
    {I : Ideal (𝓞 c.E)} (hI : I ≠ ⊥)
    (hi : ∀ x : 𝓞 c.E, x ∈ I → IsIntegral ℤ (a * x))
    (deep : Module.finrank ℚ c.E * weilHeight a ≤
      (l - (k:ℝ)) * log s.codec.base) :
    (s.slip le).cost (s.slip le') u ≤ s.budget I := by
  apply (Pad.charge_rate (s.printSlip le) (s.printSlip le')
    (Decoder.stamp_plain _ (c.near_of_eq h).lifts) hI hi
    (show 1 ≤ s.C from le_max_left ..) (fun _ => 1) (fun _ => le_rfl)
    (s.print_ok le') _).trans_eq
  · simp [budget]
  · intro σ
    rw [one_mul]
    have arch : ‖σ a‖ * s.codec.base ^ k ≤ s.codec.base ^ l := by
      have hσ := (norm_embedding_le_house a σ).trans (WeilHeightFacts.house_le_weilHeight a)
      rw [← le_div_iff₀ (pow_pos s.codec.base_pos k)]
      apply hσ.trans ((exp_le_exp.mpr deep).trans_eq _)
      rw [sub_mul,exp_sub, ← log_pow, ← log_pow,
        exp_log (pow_pos s.codec.base_pos _),exp_log (pow_pos s.codec.base_pos _)]
    apply le_trans _ (s.print_ok le')
    change ‖σ a‖ * (s.codec.C * s.codec.base ^ k) ≤ s.codec.C * s.codec.base ^ l
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left arch s.codec.C_pos.le

end Shelf
end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
