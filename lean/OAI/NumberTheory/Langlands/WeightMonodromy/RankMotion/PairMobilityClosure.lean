module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PairMobility
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Sandwich
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.ShiftedMoment

/-!
# Proof of pair mobility

Compile PP expressions into pairs of rank tests. Sandwich cuts
using these expressions. Apply layer cake and polarize.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

variable {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
variable {D : Ac.{0}} [Abel D] [Measured D]
variable {X : D} {A : Action L G X} {v : I → L}
variable {μ ν : FinLaw (I → G)} {η δ t : ℝ}

private lemma sym (h : Close t v μ ν) : Close t v ν μ := by
  intro K _ _ _ test
  rw [abs_sub_comm]
  exact h _ test

private lemma err_generated {c : ℝ} (hc : 0 ≤ c) (sc : A.amp.scale ≤ c)
    (ht : t ≤ δ) (close : Close t v μ ν)
    (herr : |η| ≤ δ * vol L) {u} (hu : Generated A v η c u) :
    μ.expect (fun s => rk (u s)) ≤ ν.expect (fun s => rk (u s)) + 3*c*δ*vol L := by
  obtain ⟨row,sub,sup,lip,eq,err⟩ := hu
  let test : Test L I G (Sb X) :=
    ⟨A.amp,c,sc,row,sub,sup,lip,fun h =>
      ⟨(A.shift h).sub,
       (len D).sb_push_monic (A.shift h).hom_monic, A.stable h, eq h⟩⟩
  have dist (s) : |rk (u s) - test.eval v s| ≤ c * (δ * vol L) :=
    ((abs_rk_sub_le_rdist ..).trans (err s)).trans (mul_le_mul_of_nonneg_left herr hc)
  have hi : μ.expect (fun s => rk (u s)) - μ.expect (test.eval v) ≤ c * (δ * vol L) := by
    rw [← μ.expect_sub]
    exact μ.expect_le (fun s _ => (abs_le.mp (dist s)).2)
  have lo : -(c * (δ * vol L)) ≤ ν.expect (fun s => rk (u s)) - ν.expect (test.eval v) := by
    rw [← ν.expect_sub]
    exact ν.le_expect (fun s _ => (abs_le.mp (dist s)).1)
  have bound := (abs_le.mp (close _ test)).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hc) (gap_nonneg ..))
  linarith

private lemma err_expr {c} (sc : A.amp.scale = 1)
    (ht : t ≤ δ) (close : Close t v μ ν) (herr : |η| ≤ δ * vol L)
    {u} (hu : Expr A v η c u) :
    μ.expect (fun s => rk (u s)) ≤ ν.expect (fun s => rk (u s)) + 6*(c+1)*δ*vol L := by
  have hc := hu.1
  rcases hu.2 with top | ⟨Q,H,r,hsc,gen,eq⟩
  · simp only [top,FinLaw.expect_const]
    rw [mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((abs_nonneg _).trans herr))
  · have both : (A.plus H).amp.scale ≤ c+1 := by
      change A.amp.scale + H.amp.scale ≤ _
      linarith
    have g := gen.mono (show c ≤ c+1 by linarith)
    have big := err_generated (by linarith) both ht close herr g
    have small := err_generated (by linarith) (by linarith) ht (sym close) herr
      (g.push Wire.proj₂)
    simp only [fun s => pp_rank_diff (eq s), FinLaw.expect_sub]
    linarith

variable [LengthComplete D]

private lemma moment {B n d c} (hB : 0 ≤ B)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (sand : Sandwich B n d c)
    (sc : A.amp.scale = 1) (close : Close t v μ ν)
    (ht : t ≤ δ) (herr : |η| ≤ δ * len D X) {f} (hf : Mobile A v η B n f)
    (R : ℝ) (hR : R = 2^n*B) {e}
    (he : d*(4*R+1)+(2*R+1)^2*(6*(c+1)*δ) ≤ e) :
    μ.expect (fun s => shifted R (f s)) ≤ ν.expect (fun s => shifted R (f s)) + e * len D X := by
  have vol_eq : vol L = len D X := by
    have h := A.amp.gap_apply ⊤ ⊥
    rw [sc,one_mul,map_top,map_bot] at h
    rw [vol, ← h,gap]
    simp
  have hr : ∀ s, (f s).InRange (-R) R := hR.symm ▸ hf.range hB
  apply (expected_shifted_le μ hr hd hd' (ν := ν) (e := 6*(c+1)*δ*vol L) ?_).trans
  · rw [vol_eq,Sb.rk_top]
    linarith [mul_le_mul_of_nonneg_right he ((len D).nonneg X)]
  · intro r
    obtain ⟨u,hu,h⟩ := sand sc hf r
    rw [← vol_eq] at herr
    exact le_trans (μ.expect_mono (fun s _ => rk_mono (h s).1))
      ((err_expr sc ht close herr hu).trans
        (add_le_add (ν.expect_mono (fun s _ => rk_mono (h s).2)) le_rfl))

private lemma pair {B : ℝ} {n : ℕ} {d c ε : ℝ} (hB : 0 ≤ B)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (sand : Sandwich B (n+1) d c)
    (sc : A.amp.scale = 1) (close : Close t v μ ν)
    (ht : t ≤ δ) (herr : |η| ≤ δ * len D X)
    {f g} (hf : Mobile A v η B n f) (hg : Mobile A v η B n g)
    (R : ℝ) (hR : R = 2^(n+1)*B)
    (he : d*(4*R+1)+(2*R+1)^2*(6*(c+1)*δ) ≤ 2*ε/3) :
    μ.expect (fun s => (f s).pair (g s)) - ν.expect (fun s => (f s).pair (g s)) ≤
      ε * len D X := by
  have sum := moment hB hd hd' sand sc close ht herr (hf.add hg) R hR he
  have l := moment hB hd hd' sand sc (sym close) ht herr hf.succ R hR he
  have r := moment hB hd hd' sand sc (sym close) ht herr hg.succ R hR he
  subst R
  simp only [fun p => expected_shifted_add p (hf.succ.range hB) (hg.succ.range hB)] at sum
  linarith only [sum,l,r]

/-- Quantitative criterion for pair accuracy. -/
public theorem pairAccuracy {B : ℝ} (hB : 0 ≤ B) (n : ℕ)
    {ε d δ : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hδ : 0 ≤ δ)
    (budget :
      let R := 2^(n+1)*B
      let c := (5 * (1 + 4 * 4^(n+1) * B/d))^(n+1)
      d*(4*R+1)+(2*R+1)^2*(6*(c+1)*δ) ≤ 2*ε/3) : PairAccuracy B n ε δ := by
  obtain ⟨c,_,cost,sand⟩ := sandwich_quant hB (n+1) hd
  let R := 2^(n+1)*B
  have he : d*(4*R+1)+(2*R+1)^2*(6*(c+1)*δ) ≤ 2*ε/3 :=
    le_trans (by dsimp [R]; gcongr) budget
  intro L I G _ _ _ _ _ D _ _ _ X A v μ ν t η f g sc close ht herr hf hg
  rw [abs_sub_le_iff]
  exact ⟨pair hB hd.le hd' sand sc close ht herr hf hg R rfl he,
    pair hB hd.le hd' sand sc (sym close) ht herr hf hg R rfl he⟩

public theorem pairMobility : PairMobility := by
  intro B hB n ε hε
  let R := 2^(n+1)*B
  have hR : 0 ≤ R := by unfold R; positivity
  let d := min (ε/3/(4*R+1)) 1
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := min_le_right _ _
  let c := (5 * (1 + 4 * 4^(n+1) * B/d))^(n+1)
  have hc : 0 ≤ c := by unfold c; positivity
  let δ := ε/3/((2*R+1)^2*(6*(c+1)))
  have he : d*(4*R+1)+(2*R+1)^2*(6*(c+1)*δ) ≤ 2*ε/3 := by
    rw [← mul_assoc _ _ δ, show _ * δ = ε/3 from mul_div_cancel₀ _ (by positivity)]
    have : d*(4*R+1) ≤ ε/3 := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
    linarith
  have hδ : 0 < δ := by unfold δ; positivity
  exact ⟨δ, hδ, pairAccuracy hB n hd hd' hδ.le he⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
