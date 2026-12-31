module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Pair
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Pairing with the signed parts of the tone
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open BlochKato Cal EN Lab Tone

variable {X : Lab finiteKit} {G : Geo finiteKit} {t : Tone X}

section

variable {ι : Type} [Fintype ι] {L : ι → Lab finiteKit}

private lemma sq (p : Parts X L) (s : ι → ℝ) :
    dist (state G (ofParts p s)) 0 ^ 2 = ∑ i, s i ^ 2 * G.rate (L i) := by
  have z : flat G p (fun _ => 0) = 0 := by simp [flat_const]
  rw [state_eq_flat, ← z, flat_dist_sq]
  simp

private lemma blend (p : Parts X L) (s u : ι → ℝ) {b : ℝ} :
    Beam G (ofParts p s) (ofParts p u) b ↔ (∑ i, s i * u i * G.rate (L i)) = b := by
  have e : dist (state G (ofParts p s)) (state G (ofParts p u)) ^ 2 =
      dist (state G (ofParts p s)) 0 ^ 2 + dist (state G (ofParts p u)) 0 ^ 2 -
      2 * ∑ i, s i * u i * G.rate (L i) := by
    rw [sq, sq, state_eq_flat, state_eq_flat, flat_dist_sq, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun h => by linarith [h.eq], ?_⟩
  rintro rfl
  exact ⟨good_ofParts .., good_ofParts .., e⟩

end

private lemma pair_retract {t' u : Tone X} (ht : Good t)
    {f : ℝ → ℝ} (hf : Monotone f) (hd : ∀ x, f x = x ∨ f x = 0)
    (hu : remap f t = u)
    {a : ℝ} (ha : 0 ≤ a) (he : a • u = t')
    {b} (hb : Beam G t' u b) :
    Beam G t' t b := by
  subst u t'
  obtain ⟨ι, _, L, p, s, rfl⟩ := ht
  rw [remap_ofParts p s hf, smul_ofParts _ _ ha, blend] at hb ⊢
  refine .trans (Finset.sum_congr rfl ?_) hb
  intro i _
  simp only [Function.comp_apply]
  rcases hd (s i) with e|e <;> simp [e]

private lemma pyra {t₁ t₂ : Tone X} (ht : Good t)
    (h₁ : remap (max 0) t = t₁) (h₂ : remap (min 0) t = t₂) :
    dist (state G t) 0 ^ 2 = dist (state G t₁) 0 ^ 2 + dist (state G t₂) 0 ^ 2 := by
  subst t₁ t₂
  obtain ⟨ι, _, L, p, s, rfl⟩ := ht
  rw [remap_ofParts (f := max 0) _ _ (monotone_const.max monotone_id),
      remap_ofParts (f := min 0) _ _ (monotone_const.min monotone_id),
      sq, sq, sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Function.comp_apply]
  rcases le_total 0 (s i) with h|h
  · simp [max_eq_right h, min_eq_left h]
  · simp [max_eq_left h, min_eq_right h]

variable {R m n : Type} [CommRing R] [Finite R]
    [Fintype m] [Fintype n] [Unique n]
    {A : Matrix n m R} {B : Matrix m n R}

local notation "Y" => Lab.ofFinite (m → R)

lemma pair_of_remap {t : Tone (Lab.ofFinite (m → R))}
    (hr : G.rate (Lab.ofFinite R) = 1)
    (hA : On A) (hB : Into B) (ht : Good t) {b} (hb : 0 < b)
    (ha : remap (max 0) t = heat Port.std A b)
    (hc : remap (min 0) t = cool Port.std B b)
    (hu : ∀ i j, |t i j| ≤ b) :
    Pair G A B t b := by
  have hot (a) (p : 0 ≤ a) :
      Beam G (L := Y) (heat Port.std A a) (heat Port.std A b) (a*b) := by
    simpa [rate_reg, hr] using hA.beam (G := G) (L := Y) Port.std p hb.le
  have cold (a) (p : 0 ≤ a) :
      Beam G (L := Y) (cool Port.std B a) (cool Port.std B b) (a*b) := by
    simpa [rate_reg, hr] using hB.beam (G := G) (L := Y) Port.std p hb.le
  refine ⟨hA, hB, ?_, ?_, ?_, hu⟩
  · intro a p
    refine pair_retract ht (f := max 0) (monotone_const.max monotone_id) ?_
      ha (div_nonneg p hb.le) ?_ (hot a p)
    · intro x
      exact (le_total 0 x).imp (fun e => max_eq_right e) (fun e => max_eq_left e)
    · funext i j
      simp only [Pi.smul_apply, smul_eq_mul, Cal.heat, single]
      split
      · rw [mul_zero]
      · exact div_mul_cancel₀ _ hb.ne'
  · intro a p
    refine pair_retract ht (f := min 0) (monotone_const.min monotone_id) ?_
      hc (div_nonneg p hb.le) ?_ (cold a p)
    · intro x
      exact (le_total x 0).imp (fun e => min_eq_right e) (fun e => min_eq_left e)
    · funext i j
      simp only [Pi.smul_apply, smul_eq_mul, cool]
      split
      · rw [mul_neg, div_mul_cancel₀ _ hb.ne']
      · rw [mul_zero]
  · apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [pyra ht ha hc, (hot _ hb.le).self, (cold _ hb.le).self, mul_pow, Real.sq_sqrt]
    · ring
    · norm_num

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
