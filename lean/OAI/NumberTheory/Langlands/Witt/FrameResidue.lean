module

public import OAI.NumberTheory.Langlands.Witt.Frame.FrameMap
public import OAI.NumberTheory.Langlands.BallField

/-!
# Reduction of the ring of frames
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "L" => Laurent p (unitBall K)
local notation "k" => Laurent p (resField K)

private theorem map_zero_of_bracket {s : ℝ} (hs : 0 < s)
    (a : L) (ha : a ∈ Laurent.bracket p K s) :
    Laurent.map (unitBall.residue K) a = 0 := by
  apply Laurent.ext_digit
  intro i
  rw [Laurent.digit_map, Laurent.digit_zero, unitBall.residue_eq_zero,
    ← pRad_zero (p := p)]
  exact lt_of_le_of_lt (Laurent.mem_bracket.mp ha i) (pRad_lt_pRad.mpr hs)

namespace Frame

variable (p K) in
/-- Reduction to rational Witt vectors of the residue field. -/
public def red : Frame p K →+* k :=
  liftAt 1 _ (map_zero_of_bracket zero_lt_one)

public section

@[simp] lemma red_of (a : L) :
    red p K (of a) = Laurent.map (unitBall.residue K) a := by
  rw [red, liftAt_of]

lemma red_eq_zero {s : ℝ} (hs : 0 < s) {x : Frame p K}
    (hx : x ∈ ideal p K s) : red p K x = 0 := by
  obtain ⟨a, ha⟩ := approx x (max 1 s)
  have h : red p K (x - of a) = 0 := by
    unfold red
    exact liftAt_eq_zero _ _ _ (ideal_anti (le_max_left _ _) ha)

  rw [map_sub, sub_eq_zero, red_of] at h
  rw [h]
  apply map_zero_of_bracket hs
  rw [← of_mem_ideal, mem_ideal, ← sub_mem_ideal.mp (ideal_anti (le_max_right _ _) ha)]
  exact hx

@[simp] lemma red_frob (x : Frame p K) :
    red p K (frob x) = Laurent.frob (red p K x) := by
  refine hom_ext_at 1 ((red p K).comp frob.toRingHom)
    (Laurent.frob.toRingHom.comp (red p K)) ?_ ?_ ?_ x
  · intro y hy
    have hp : 0 < (p : ℝ) * 1 := by simpa using
      (by exact_mod_cast (Fact.out : p.Prime).pos : (0 : ℝ) < p)
    exact red_eq_zero hp (frob_mem_ideal.mpr hy)
  · intro y hy
    rw [RingHom.comp_apply, red_eq_zero zero_lt_one hy, map_zero]
  · intro a
    change red p K (frob (of a)) = Laurent.frob (red p K (of a))
    rw [frob_of, red_of, red_of]
    exact Laurent.ext_digit (by simp)


variable (p K)

lemma red_surjective : Function.Surjective (red p K) := by
  intro x
  obtain ⟨b, hb⟩ := x.eventually_digit_zero
  have h (i) : ∃ y, unitBall.residue K y = x.digit i ∧ (i < b → y = 0) := by
    by_cases hi : i < b
    · exact ⟨0, by rw [map_zero, hb _ hi], fun _ => rfl⟩
    · obtain ⟨y, hy⟩ := unitBall.residue_surjective K (x.digit i)
      exact ⟨y, hy, fun hn => (hi hn).elim⟩
  choose f hf hf' using h
  obtain ⟨a, ha⟩ := Laurent.exists_digit (p := p) f ⟨b,hf'⟩
  exact ⟨of a, Laurent.ext_digit (by simp [ha, hf])⟩

end
end Frame
end OAI.NumberTheory.Langlands.Witt
