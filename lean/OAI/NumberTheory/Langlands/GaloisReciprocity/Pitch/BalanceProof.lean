module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Balance
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rectangular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.PNT.Hecke

/-!
# Balance by PNT on the common pool
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

open Real PNT _root_.Filter

theorem balance_of [PrimeTheorem] : PrimeBalance := by
  constructor
  · intro S w d hS hw _
    have hr : (-1:ℝ) / 100 ≤ 0 := by norm_num
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((((eventually_ge_atTop (1:ℝ)).and
      (far_of_cofinite hS)).and (PrimeTheorem.asymptotic.fine hr)).and (hw.fine hr))
    refine ⟨M,fun s hs K L H hl hh => ?_⟩
    obtain ⟨⟨⟨hm,hfar⟩,f⟩,g⟩ := hM s.M hs
    have e : exp (-1 / 100 * s.M) = s.d := by unfold Scale.d; congr 1; ring
    rw [e] at f g
    have h : s.M ^ 4 ≤ H.band.lo - L.band.hi :=
      ((pow_le_pow_right₀ hm (by decide : 4 ≤ 74)).trans hh.left).trans
        (by linarith only [hl.right, pow_nonneg (zero_le_one.trans hm) 64])
    refine ⟨Rectangular.pool L H, fun p hp => hfar p ?_, ?_⟩
    · exact (le_self_pow₀ hm (by decide : 4 ≠ 0)).trans
        (h.trans (((Rectangular.mem_pool L H p).mp hp).1))
    · constructor
      · intro X hx sx
        simpa only [one_mul, Shape.mass, sx, box, Side.mass_low, Side.mass_high,
          Box.moment_profile] using Rectangular.low L H h f X.thick hh.mini.1 hx
      · intro X hx sx
        simpa only [one_mul, Shape.mass, sx, box, Side.mass_low, Side.mass_high,
          Box.mass_profile] using Rectangular.high L H h f X.thick hl.mini.1 hx
      · simpa only [Shape.mass, box, Side.mass_low, Side.mass_high, Box.moment_profile]
          using Rectangular.low (K := K) L H h g L.profile hh.mini.1
            (.of_forall fun _ => le_rfl)
  · intro S hS
    obtain ⟨M,hM⟩ := eventually_atTop.mp (PNT.supply hS)
    refine ⟨max M 4,fun s hs P hP => ?_⟩
    obtain ⟨hs,h4⟩ := max_le_iff.mp hs
    have hm : 1 ≤ s.M := by linarith
    have h := le_self_pow₀ hm (by decide : 75 ≠ 0)
    obtain ⟨t,rfl,a,b⟩ : ∃ t, P = exp t ∧ s.M ≤ t ∧ t ≤ s.M ^ 75 :=
      hP.elim (fun e => ⟨_,e,le_rfl,h⟩) (fun e => ⟨_,e,h,le_rfl⟩)
    obtain ⟨T,hT,c⟩ := hM t (hs.trans a)
    refine ⟨T,hT,c.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    rw [pow_succ]
    nlinarith only [b,h,h4]

theorem primeBalance : PrimeBalance := by
  exact @balance_of PNT.primeTheorem

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
