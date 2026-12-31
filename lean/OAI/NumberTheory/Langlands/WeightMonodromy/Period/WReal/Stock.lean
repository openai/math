module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Ink
public import OAI.ArithmeticGeometry.Langlands.Adic.AxTransport
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Tiny

/-!
# Stock: normalized annulus periods and their motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Adic Matrix

variable [Theory] (P : Spread) (S : Sheet P.E (AbsGal P.F) P.d)
variable [NormedAlgebra ℚ_[P.p] S.K]

abbrev C (P : Spread) := Tilt P.p (Cp P.p)
abbrev R := Canvas P.p S.K
abbrev M := BoxMat P.d (R P S)
abbrev io : BoxMat P.d S.O →+* M P S := (stain P.p S).mapMatrix
abbrev act (f : RingB P.p →ₐ[ℚ_[P.p]] RingB P.p) : M P S →+* M P S :=
  (shift f).mapMatrix
abbrev twist (g : Gp P.p) := act P S (B.galois _ g)
abbrev sigma (n : ℕ) : RingB P.p →ₐ[ℚ_[P.p]] RingB P.p :=
  B.phi _ _ n (fits_allPlus_zpow ..)
abbrev kappa := (stain P.p S).comp (zinc P.p S)

/-- Normalized evaluation of semistable periods. -/
structure Stock (z : C P) where
  U : M P S
  V : M P S
  delta : RingB P.p
  c : ℕ → RingB P.p
  du : Dim (1 / 2) U 1
  dv : Dim 1 V 1
  dd : High 1 delta 1
  dc (k : ℕ) (hk : k ≠ 0) : High 1 (c k) 1
  td : Thin delta
  tc : Thin (c 1)
  c0 : c 0 = 1
  right : U * V = dye S.K delta • 1
  left : V * U = dye S.K delta • 1
  phi (j : ℕ) :
    act P S (sigma P (P.f * j)) U = io P S (S.Φ ^ j) * U
  galois (i : AbsGal P.L) (l : ℕ) (hl : P.d ≤ l) :
    U * io P S (S.A (P.loc.galMap i)) =
      ∑ k : Fin l,
        (kappa P S (Tilt.kummer z (P.base.galMap i)) ^ k.val) •
          (dye S.K (c k.val) •
            (io P S S.N ^ k.val * twist P S (P.base.galMap i) U))

lemma dim_io (s : ℝ) (x : BoxMat P.d S.O) :
    Dim s (io P S x) 0 :=
  fun _ _ => dark_stain _ _ _

lemma divisible {n : ℕ} {a : S.O} (ha : (P.p : S.O) ^ n ∣ a) :
    Dark 1 (stain P.p S a) n := by
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul, map_pow, map_natCast]
  simpa using (Dark.p_pow n).mul (dark_stain S 1 b)

namespace Stock
variable {P S} {z : C P} (s : Stock P S z)

lemma dim_u : Dim 1 s.U 1 := s.du.rise (by norm_num) (by norm_num)

lemma dim_twist (g : Gp P.p) : Dim 1 (twist P S g s.U) 1 := by
  intro i j k
  change High 1 (coord k (shift _ (s.U i j))) 1
  rw [coord_shift]
  exact (s.dim_u i j k).galois (show (0:ℝ)<1 from zero_lt_one) g

private lemma fixed {h : ℕ} {i : AbsGal P.L} (hi : Quiet P S z h i) :
    Dim 1 (twist P S (P.base.galMap i) s.U - s.U) h := by
  have ha : Dim 1 (s.U * io P S (S.A (P.loc.galMap i)) - s.U) h := by
    rw [← mul_sub_one, ← map_one (io P S), ← map_sub]
    exact (s.dim_u.mul (show Dim _ _ (h:ℝ) from fun _ _ => divisible _ _ (hi.1 _ _))).mono
      (by linarith)
  refine Dim.trans (Dim.symm ?_) ha
  rw [s.galois i (P.d + 1) (by omega), Fin.sum_univ_succ]
  simp only [Fin.val_zero, s.c0, map_one, pow_zero, one_mul, one_smul, add_sub_cancel_left]
  refine Dim.sum fun k _ => ?_
  have hk : k.succ.val ≠ 0 := Nat.succ_ne_zero _
  have hu : (P.p : ℤ_[P.p]) ^ h ∣ Tilt.kummer z (P.base.galMap i) ^ k.succ.val :=
    hi.2.trans (dvd_pow_self _ hk)
  have hu' := map_dvd (zinc P.p S) hu
  rw [map_pow, map_natCast] at hu'
  rw [← map_pow]
  exact (Dim.smul (divisible P S hu') (Dim.smul (Dark.dye (s.dc _ hk))
    (((dim_io P S 1 S.N).pow _).mul (s.dim_twist _)))).mono (by linarith)

theorem moves [AxTransport] (hz : z ≠ 0)
    (hf : ∀ i, P.base.galMap i • z.sharp = z.sharp) :
    ∃ m : ℕ, ∀ K : ℕ, m ≤ K → ∀ h : ℕ,
      ∀ (y : C P →+* C P) (hy : ∀ x, ‖y x‖ = ‖x‖)
        (g : Gp P.p), SharpClose y g ((K : ℝ) * ((h : ℝ) + 1) ^ 2) →
        Dim (rad h)
          (act P S (B.map _ _ y fun x => (hy x).le) s.U - twist P S g s.U) (precision h) := by
  obtain ⟨k, hk⟩ := AxTransport.compare P.p (1 / 2) (by norm_num)
  obtain ⟨c, hc⟩ := tiny S hz hf
  refine ⟨c * (k * 2 + 1) + 4 * k, fun K hK h y hy g hg => Dim.rise ?_ zero_lt_one (rad_one _)⟩
  let H := 2 * (h + 1)
  have hle : precision h ≤ (H : ℝ) := by unfold precision H; push_cast; linarith
  apply Dim.mono _ hle
  intro a b l
  obtain ⟨M, hM, hd, hf⟩ := hc (k * H) (coord l (s.U a b)) (fun i hi => by
    have t := s.fixed hi a b l
    rw [Matrix.sub_apply, map_sub] at t
    change High _ (coord _ (shift _ _) - _) _ at t
    rwa [coord_shift] at t)
  rw [Matrix.sub_apply, map_sub]
  change High _ (coord _ (shift _ _) - coord _ (shift _ _)) _
  rw [coord_shift, coord_shift]
  refine hk H _ ?_ y hy g hg M hd .allPlus
    (show (0:ℝ) < 1 - 1 / 2 by norm_num) (show (0:ℝ) < 1 + 1 / 2 by norm_num) _ ?_ ?_ ?_
  · exact_mod_cast (show c * (k * H + 1) + k * H ^ 2 ≤ K * (h + 1) ^ 2 by
      calc
        _ ≤ c * ((k * 2 + 1) * (h + 1) ^ 2) + k * H ^ 2 := by
          gcongr
          calc
            _ ≤ (k * 2 + 1) * (h + 1) := by unfold H; nlinarith
            _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (c * (k * 2 + 1) + 4 * k) * (h + 1) ^ 2 := by unfold H; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hK)
  · rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact high_zero_iff.mp ((s.du a b l).mono zero_le_one)
  · exact high_zero_iff.mp ((rise (s.dim_u a b l) zero_lt_one (by norm_num)).mono zero_le_one)
  · simpa [High] using hf

end Stock
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
