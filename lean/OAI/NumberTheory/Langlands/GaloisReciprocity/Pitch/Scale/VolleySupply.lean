module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.VolleyGeometry

/-! Auxiliary prime supply: avoid a small time band at every pitch. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Filter Real

namespace Scale

open ArithmeticIntersections

set_option backward.isDefEq.respectTransparency.types false in
private lemma card_of_close {w : ℝ} (hw : 0 ≤ w) (A : Finset Nat.Primes)
    (hclose : ∀ p ∈ A, ∀ q ∈ A, (p.val : ℝ) ≤ q.val + w) : (A.card : ℝ) ≤ w + 1 := by
  rcases A.eq_empty_or_nonempty with he|h
  · simp [he]; linarith
  obtain ⟨p,hp,hmin⟩ := A.exists_min_image Subtype.val h
  have hm : A.image Subtype.val ⊆ Finset.Icc p.val (p.val + ⌊w⌋₊) := by
    simp only [Finset.image_subset_iff]
    intro q hq
    have hle := hmin q hq
    have hle' : q.val - p.val ≤ ⌊w⌋₊ := Nat.le_floor (by
      rw [Nat.cast_sub hle]; linarith [hclose q hq p hp])
    exact Finset.mem_Icc.mpr ⟨hle, by omega⟩

  have hh := Finset.card_le_card hm
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Nat.card_Icc] at hh
  have hn : A.card ≤ ⌊w⌋₊ + 1 := le_trans hh (by omega)
  exact le_trans (b := (⌊w⌋₊ : ℝ) + 1) (by exact_mod_cast hn) (by linarith [Nat.floor_le hw])

variable {s : Scale} {d : Side} {a : Arc} {x : Box}

private lemma close (ha : s.Mini a) (hx : s.Mini x.band)
    {p q : Nat.Primes} {j : ℕ} (hj : 2 ≤ j) (hp : s.Range d p)
    (h : ¬Disjoint a.region ((s.volley d x p).target j).band.region)
    (h' : ¬Disjoint a.region ((s.volley d x q).target j).band.region) :
    (p.val : ℝ) ≤ q.val + 8 * s.d * s.P d := by
  have hsub : logPrime p - logPrime q ≤ 4*s.d := by
    obtain ⟨_, ⟨_,_⟩, ⟨l,r⟩⟩ := Set.not_disjoint_iff.mp h
    obtain ⟨_, ⟨_,_⟩, ⟨l',r'⟩⟩ := Set.not_disjoint_iff.mp h'
    have hx' := hx.2; have ha' := ha.2
    unfold FBand.len at hx' ha'
    have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le hj')]
    apply le_trans _ (le_mul_of_one_le_left (by linarith [s.d_pos]) hj')
    cases d <;> simp [volley, low, high] at l r l' r' <;> linarith

  have hp0 : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  have hratio : 1-4*s.d ≤ (q.val : ℝ)/p.val := by
    apply le_trans (show _ ≤ exp (logPrime q - logPrime p) by
      linarith [add_one_le_exp (logPrime q - logPrime p)])
    unfold logPrime
    rw [exp_sub, exp_log (by exact_mod_cast q.prop.pos), exp_log hp0]
  rw [le_div_iff₀ hp0] at hratio
  linarith [mul_le_mul_of_nonneg_left hp.2 s.d_pos.le]

/-- Out of a supply we can keep half even avoiding every pitch intersection
with the small activated band. -/
lemma retain (h : s.Large) (hx : s.Mid x) (hx' : s.Mini x.band) (ha : s.Mini a)
    (A : Finset Nat.Primes) (range : ∀ p ∈ A, s.Range d p)
    (supply : 20 * s.M * s.d * s.P d ≤ A.card) :
    ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∀ p ∈ B, (s.volley d x p).Aux s a := by
  classical
  let bad := fun j => A.filter fun p =>
    ¬Disjoint a.region ((s.volley d x p).target j).band.region
  let steps := Finset.Icc 2 s.m
  let B := A \ steps.biUnion bad
  refine ⟨B, Finset.sdiff_subset, ?_, ?_⟩
  · have one : 1 ≤ s.d * s.P d := by
      rw [Scale.d, P_eq, ← exp_add, one_le_exp_iff]
      linarith [h.m_power d, h.one]
    have bound j (hj : j ∈ steps) : ((bad j).card : ℝ) ≤ 10 * s.d * s.P d := by
      apply le_trans (card_of_close (w := 8*s.d*s.P d) (by linarith) _ ?_) (by linarith)
      intro p hp q hq
      obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
      exact close ha hx' (Finset.mem_Icc.mp hj).1 (range p hp1) hp2 (Finset.mem_filter.mp hq).2

    have small : ((steps.biUnion bad).card : ℝ) ≤ s.M * (10 * s.d * s.P d) := calc
      _ ≤ ∑ j ∈ steps, ((bad j).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := steps) (t := bad))
      _ ≤ ∑ _ ∈ steps, 10 * s.d * s.P d := Finset.sum_le_sum bound
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        unfold M
        have hn : steps.card ≤ s.m := by simp [steps]
        exact_mod_cast hn
    have n : A.card ≤ B.card + (steps.biUnion bad).card :=
      Finset.card_le_card_sdiff_add_card
    have : (A.card : ℝ) ≤ B.card + (steps.biUnion bad).card := by exact_mod_cast n
    exact_mod_cast (show (A.card : ℝ) ≤ 2 * B.card by linarith)
  · intro p hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_sdiff.mp hp
    apply aux h hx hx' (range p hp1)
    intro j hj hu
    by_contra hj'
    exact hp2 (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_Icc.mpr ⟨hj, hu⟩, Finset.mem_filter.mpr ⟨hp1, hj'⟩⟩)


/-- Obtain a good auxiliary volley by averaging. Fees are in units of
`center.mass`. The conclusion bounds even error in units of the
substantially smaller lens area. -/
lemma select (h : s.Large) (hx : s.Mid x) (hx' : s.Mini x.band) (ha : s.Mini a)
    (A : Finset Nat.Primes) (range : ∀ p ∈ A, s.Range d p)
    (supply : 20 * s.M * s.d * s.P d ≤ A.card)
    (fee : Volley → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (cost : ∀ B ⊆ A, (∀ p ∈ B, (s.volley d x p).Aux s a) →
      ∑ p ∈ B, fee (s.volley d x p) ≤ b) :
    ∃ p ∈ A, (s.volley d x p).Aux s a ∧
      fee (s.volley d x p) ≤ s.reward d * s.d * b := by
  obtain ⟨B,hBA,hcard,hB⟩ := retain h hx hx' ha A range supply
  have many : s.d * s.P d ≤ B.card := by
    have ht : (A.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hcard
    have hp := mul_le_mul_of_nonneg_right h.one
      (mul_nonneg s.d_pos.le (s.P_pos d).le)
    linarith
  have weight : 1 ≤ (B.card : ℝ) * (s.reward d * s.d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right many (mul_nonneg (s.reward_pos d).le s.d_pos.le))
    change 1 ≤ s.d * s.P d * (exp (-s.power d / 2) * s.d)
    rw [Scale.d, P_eq, ← exp_add, ← exp_add, ← exp_add, one_le_exp_iff]
    linarith [h.m_power d, h.one]

  have hne : B.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos s.d_pos (s.P_pos d)).trans_le many)
  by_contra! hn
  apply (cost B hBA hB).not_gt
  calc b
    _ ≤ ((B.card : ℝ) * (s.reward d * s.d)) * b := le_mul_of_one_le_left hb weight
    _ = ∑ _ ∈ B, s.reward d * s.d * b := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ < _ := Finset.sum_lt_sum_of_nonempty hne fun p hp => hn p (hBA hp) (hB p hp)

end Scale
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
