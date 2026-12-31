module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Clip.ClipProfit
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Profit
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Work

/-!
# Variance for a single light layer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

namespace Clip
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {d : L → ℝ} {F X Y : Score L} {c k : ℝ}
variable {H S v μ : ℝ}

/-- Two consequences of integrating the clipped profit. -/
lemma calm (h : Clip d H S v) (r : Regular d c)
    (hp : 0 < H) (le : H ≤ S) (hv : 0 ≤ v)
    (mean : d ⊤ = μ * rk (⊤ : L)) :
    Calm d μ (2 * (H^2 + v)) ∧
    (0 < rk (⊤ : L) → μ^2 ≤ 2 * (H^2 + v)) := by
  have w : (slope d).nd2 0 ^ 2 ≤ 2 * (H^2 + v) := by
    rcases (rk_nonneg (⊤ : L)).eq_or_lt with z|p
    · simp [Score.nd2,z.symm]
      positivity
    have i := h.integral_le r hp le
    rw [r.integral_profit (h.range r) (by linarith only [hp,le])] at i
    apply le_of_mul_le_mul_left _ p
    linarith only [i]
  refine ⟨⟨mean,?_⟩,?_⟩
  · -- Centered optimizer has mean zero; test it against the uncentered bound.
    let F := slope (center d μ)
    have hf : F.L2 := (r.center μ).bounded.l2
    have hz : F.nmean = 0 := by
      unfold Score.nmean F
      rw [(r.center μ).mean, center, mean]
      ring

    intro X hx
    calc earn _ _ X
      _ ≤ earn (center d μ) 0 F := by
        unfold F
        rw [(r.center μ).earn_slope]
        exact (le_add_of_nonneg_right (by positivity)).trans ((r.center μ).gap_zero hx)
      _ = earn d 0 F := by rw [earn,r.gross_center μ hf.l1,hz,mul_zero,sub_zero]; rfl
      _ ≤ (slope d).nd2 0 ^ 2 / 2 :=
        (le_add_of_nonneg_right (by positivity)).trans (r.gap_zero hf)
      _ ≤ _ := by linarith only [w]
  · intro p
    have l := nmean_le r.bounded.l2
    rw [Score.nmean,r.mean,mean,mul_div_cancel_right₀ _ p.ne'] at l
    rw [← sq_abs μ]
    exact (pow_le_pow_left₀ (abs_nonneg μ) l 2).trans w

end Clip

namespace Block

open CategoryTheory.Langlands
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {J L : Type} [Fintype J]

variable {B : Book M J L} {q : Params} {v : ℝ}
    {X : Block W f Unit}

omit [LengthComplete D] in
lemma lamp_works (h : X.Lamp (X.lift ()) B q v) (s₀ : Dial L) : X.Works B q := by
  have w (s : Unit → Dial L) {x} (hx : InCube x) : X.Fair (B.rates q s x) q.R :=
    ⟨h.toStudio,h.valid.R_pos.le,fun _ => h.paid (s ()) hx⟩
  exact ⟨h.toRegime, B.rates_zero q (fun _ => s₀) ▸ w (fun _ => s₀) zero_inCube, w⟩

variable [TensorExact C] [TensorMeasured D]

lemma lamp_steady (h : X.Lamp (X.lift ()) B q v)
    (s : Unit → Dial L) {x} (hx : InCube x) {μ}
    (mean : B.rate q (s ()) x (X.lift ()).obj = μ * len D X.out) :
    X.Steady (B.rates q s x) q.R μ (q.budget v) ∧
    (0 < len D X.out → μ ^ 2 ≤ q.budget v) := by
  have k := (lamp_works h (s ())).spin s hx
  have a : X.fees (B.rates q s x) q.R ⊤ = μ * rk (⊤ : Sb X.out) := by
    rw [k.fees_top,Sb.rk_top,Fintype.sum_unique]
    exact mean
  have b (Z : Stage f) :
      Calm ((X.pad Z).fees (B.rates q s x) q.R) μ (q.budget v) ∧
      (0 < rk (⊤ : Sb (X.pad Z).out) → μ ^ 2 ≤ q.budget v) := by
    have j : Clip ((X.pad Z).fees (B.rates q s x) q.R)
        (q.H/q.c) (q.S/q.c) (v/q.c^2) := by
      unfold fees
      simp only [Fintype.sum_unique]
      exact h.clip (s ()) hx Z
    rw [show q.budget v = 2 * ((q.H/q.c)^2 + v/q.c^2) by
      rw [Params.budget,div_pow,← add_div]; ring]
    apply j.calm (k.pad Z).regular (div_pos h.valid.H_pos h.valid.c_pos)
      h.H_le (div_nonneg h.cost (sq_nonneg _))
    erw [← (k.fee_pre Z).top,a,(pre Z.out X.out).rk_top_scale]
    ring
  have v0 := h.cost
  refine ⟨⟨k,by unfold Params.budget; positivity,fun Z => (b Z).1⟩,fun p => (b (Stage.unit f)).2 ?_⟩
  rw [Sb.rk_top]
  change 0 < len D (tUnit D ⊗ₒ X.out)
  rwa [len_tObj,len_tUnit,one_mul]

end Block
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
