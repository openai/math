module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Basic

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT
open scoped unitInterval

section Geometry

variable {Z : Type*} [MetricSpace Z] [Space Z]

private lemma diagonal {m a b x : Z} {p q d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : dist m a = p)
    (hb : dist m b = q)
    (hab : dist a b = p + q)
    (hxa : dist x a ^ 2 = d)
    (hxm : dist x m ^ 2 = d + p ^ 2) :
    d + (p + q) ^ 2 ≤ dist x b ^ 2 := by
  let r : I := ⟨p / (p+q), unitInterval.div_mem hp.le (by positivity) (by linarith)⟩
  have hr : (r:ℝ) * (p + q) = p := div_mul_cancel₀ _ (by positivity)
  have hm : m = chord a b r :=
    eq_chord (by rw [ha, hab, hr]) (by rw [hb, hab, sub_mul, hr]; linarith)
  have h := cn a b r x
  rw [← hm, hxm, hxa, hab, ← show ((r:ℝ) * (p + q)) ^ 2 = p ^ 2 from by rw [hr]] at h
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) from div_pos hp (by positivity))
  linear_combination h

private lemma strip (m a b n x y : Z) (p q d : ℝ)
    (ha : dist m a = p)
    (hx : dist n x = p)
    (hxa : dist x a ^ 2 = d)
    (hxm : dist x m ^ 2 = d + p ^ 2)
    (hb : dist m b = q)
    (hy : dist n y = q)
    (hyb : dist y b ^ 2 = d)
    (hym : dist y m ^ 2 = d + q ^ 2)
    (hab : dist a b = p + q) :
    dist x y = p + q := by
  by_cases ex : n = x
  · rw [← ex, hy, ← hx, ← ex, dist_self, zero_add]
  by_cases ey : n = y
  · rw [← ey, dist_comm, hx, ← hy, ← ey, dist_self, add_zero]
  have hp : 0 < p := hx ▸ dist_pos.mpr ex
  have hq : 0 < q := hy ▸ dist_pos.mpr ey
  apply le_antisymm
  · rw [← hx, ← hy, dist_comm n x]
    exact dist_triangle ..
  have hxb := diagonal hp hq ha hb hab hxa hxm
  have hya := diagonal hq hp hb ha (by rw [dist_comm, hab, add_comm]) hyb hym
  have h := cross_le x y a b
  rw [hab, cross, hxa, hyb] at h
  apply le_of_mul_le_mul_right _ (add_pos hp hq)
  linear_combination h + hxb/2 + hya/2

end Geometry

variable (B : Broadcast) (X : Type) [Alphabet X]

private lemma common (f : X → Equiv.Perm X)
    (hf : ∀ p, Function.Bijective (fun x => f x p))
    {a c s t : ℝ} (ha : a ≤ s) (hs : s ≤ c) (ht : c ≤ t) :
    dist (B.ghz X a s ⊠ B.ghz X a c)
      (run (byKey f) (B.ghz X a c ⊠ B.ghz X a t)) =
        dist (B.ghz X a s) (B.ghz X a t) := by
  -- g p computes y from x, h y computes p from x
  let g (p : X) := Equiv.ofBijective _ (hf p)
  let h (y : X) : X ≃ X := {
    toFun x := (f x).symm y
    invFun p := (g p).symm y
    left_inv x := (Equiv.symm_apply_eq _).mpr ((f x).apply_symm_apply y).symm
    right_inv p := (Equiv.symm_apply_eq _).mpr ((g p).apply_symm_apply y).symm
  }
  let sw := swapG (A := X) (B := X)
  have e : byKey f ⨟ (sw ⨟ byKey h) = (sw ⨟ byKey g) ⨟ sw := by
    apply Equiv.ext
    rintro ⟨x, p⟩
    exact Prod.ext rfl ((f x).symm_apply_apply p)
  rw [← dist_run (sw ⨟ byKey h), ← run_seq, e,
    run_seq, run_seq _ swapG, run_seq, run_swap, run_swap,
    B.run_byKey_ghz h le_rfl ha hs, B.run_byKey_ghz g le_rfl (ha.trans hs) ht,
    run_swap, dist_pack_left]

private lemma vertical {a s t : ℝ} (ha : a ≤ s) (hst : s ≤ t) :
    dist (B.ghz X a s) (B.ghz X a t) = (t - s) * √(width X) := by
  apply (sq_eq_sq₀ dist_nonneg
    (mul_nonneg (sub_nonneg.mpr hst) (Real.sqrt_nonneg _))).mp
  rw [B.dist_ghz_sq X ha (ha.trans hst), mul_pow, Real.sq_sqrt (width_nonneg _)]
  ring

/-- Top-temperature tap crossing with the second interval bottom allowed higher. -/
public theorem dist_cross_sq (f : X → Equiv.Perm X)
    (hf : ∀ p, Function.Bijective (fun x => f x p))
    {a b c s t : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ≤ s) (hs : s ≤ c) (ht : c ≤ t) :
    dist (B.ghz X a s ⊠ B.ghz X b c)
      (run (byKey f) (B.ghz X a c ⊠ B.ghz X b t)) ^ 2 =
        (t-s)^2 * width X := by
  have hac := ha.trans hs
  have hat := hac.trans ht
  have hbt := hbc.trans ht
  rw [← Real.sq_sqrt (width_nonneg X), ← mul_pow,
    show t-s = c-s + (t-c) from by ring, add_mul]
  congr 1
  refine strip (B.ghz X a c ⊠ B.ghz X a c) (B.ghz X a s ⊠ B.ghz X a c)
    (run (byKey f) (B.ghz X a c ⊠ B.ghz X a t)) (B.ghz X a c ⊠ B.ghz X b c)
    _ _ _ _ ((b-a)^2 * width X) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dist_pack_right, dist_comm, vertical B X ha hs]
  · rw [dist_pack_right, dist_comm, vertical B X ha hs]
  · rw [dist_pack_left, B.dist_ghz_sq X hbc hac]
    ring
  · rw [sq_pack, vertical B X ha hs, B.dist_ghz_sq X hbc hac]
    ring
  · rw [← B.run_byKey_ghz f le_rfl hac le_rfl, dist_run,
      dist_pack_left, vertical B X hac ht]
  · rw [← B.run_byKey_ghz f hab hbc le_rfl, dist_run,
      dist_pack_left, vertical B X hbc ht]
  · rw [dist_run, dist_pack_left, B.dist_ghz_sq X hbt hat]
    ring
  · rw [← B.run_byKey_ghz f le_rfl hac le_rfl, dist_run,
      dist_pack_left, B.dist_ghz_sq X hbt hac]
    rw [mul_pow (t-c), Real.sq_sqrt (width_nonneg _)]
    ring
  · rw [common B X f hf ha hs ht, vertical B X ha (hs.trans ht)]
    ring

end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
