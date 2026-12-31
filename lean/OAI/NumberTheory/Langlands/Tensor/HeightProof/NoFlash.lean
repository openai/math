module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Bump
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Boundary
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Cover

/-! Ruling out local opportunities at modular spectral prices. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

variable {X K : Type} [Finite X] [Nonempty X] [Field K] [NumberField K]
  {S : Stage K} {w h b : ℝ} {U : Set (spectrum X K w)}
  {D C Y : Test X K} {m : ℕ}
  [SpectrumAPI] [ModularAPI]

private theorem cover_flash
    (flash : Flash S U h b) (hw : 0 < w)
    (hm : 0 < m) (hC : Normal C) (hD : D ≠ 0)
    (lowD : ∀ p : spectrum X K w, value p.1 D ≤ value p.1 C + m * low U h p)
    (highY : ∀ p : spectrum X K w, value p.1 C + m * (upper U h b p + 5) ≤ value p.1 Y) :
    Covered S w D Y := by
  intro c hc
  obtain ⟨a,ha,atomic⟩ := hC.menu S w
  obtain ⟨M,Z,_,_,j,R,σ,l,hM,hR,hl,small,lower,hj,menu⟩ := flash (1/(c+a)) (by positivity)
  refine ⟨M,Z,inferInstance,inferInstance,j,(Test.relabel j C)^M * R^m,
    σ,l,hM,?_,hj,hl,?_⟩
  · have hJ := relabel_ne j hC.ne
    refine boundary_compare hw (pow_ne_zero M hD)
      (mul_ne_zero (pow_ne_zero _ hJ) (pow_ne_zero _ hR)) ?_
    intro q law respects mem
    let p : spectrum X K w := ⟨_,mem⟩
    have hi : M * low U h p ≤ value q R := by
      have nn := value_nonneg law R
      unfold low
      split
      · rcases max_choice (h-1) 0 with e|e
        · rw [e]; exact lower q law respects mem ‹_›
        · rwa [e,mul_zero]
      · rwa [mul_zero]
    rw [value_pow mem.1 hD, value_mul law (pow_ne_zero _ hJ) (pow_ne_zero _ hR),
      value_pow law hJ, value_relabel, value_pow law hR]
    change M * value p.val D ≤ M * value p.val C + _
    linarith only [mul_le_mul_of_nonneg_left (lowD p) (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m)]
  · have law := fun p => (hj p).1
    refine (Menu.mul law ((atomic j hj l).pow law M) (menu.pow law m)).mono ?_
    intro p
    simp only [Pi.add_apply]
    have := (le_div_iff₀ (by positivity)).mp small
    have k : value p.1 C + l*a + m*upper U h b p ≤ value p.1 Y - 1 - l*c := by
      linarith only [highY p,this,show (1:ℝ) ≤ m by exact_mod_cast hm]
    linarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg M)]

/-- There can be no opportunity on an open neighborhood of a modular
spectral price of positive width. Otherwise use continuous-function
approximation by differences of prices to prepare fixed challenges
C,D,Y on this boundary. The opportunities certify a modular comparison
from D to Y, via the cover (consume C, use its menu; its cost negligible
at small tradeoff). But D is priced higher. -/
theorem no_flash [PoweringAPI] (hw : 0 < w) (op : IsOpen U)
    {center} (mem : center ∈ U) (respects : center.1.Respects Modular) :
    ¬ Flash S U h b := by
  intro flash
  obtain ⟨m,C,D,Y,hm,hC,hD,hY,gain,lowD,highY⟩ := challenges hw op mem h b
  obtain ⟨_,_,A,t,full,int,rfl⟩ := hD.rep
  have k := cover_flash flash hw hm hC hD.ne lowD highY
  have bad := respects.le (k.modular_mk hw full int hY.ne)
  rw [price_eq center.2.1 hD.ne, price_eq center.2.1 hY.ne, WithBot.coe_le_coe] at bad
  exact gain.not_ge bad

end OAI.NumberTheory.Langlands.Tensor.HeightProof
