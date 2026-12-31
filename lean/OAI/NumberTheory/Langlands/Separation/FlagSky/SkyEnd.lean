module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyStart
public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyCloud
public import OAI.NumberTheory.Langlands.Separation.Cloud.CloudCLT
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# End of Gaussian argument: sampling batched families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

open Filter ProbabilityTheory MeasureTheory

variable {A : ℕ → Stage} {X : Obj A}
  {ε : ℝ} {k N : ℕ}

private theorem realize (hk : 0 < k) (hsmall : (√k)⁻¹ < ε/3)
    (P : Family X) (h : P.Independent) (v : P.var 1 = 1)
    (fine : Cloud.Fine N ε k (P.cloud h v)) :
    ∃ i, Result (A i) N k ε := by
  have hs : 0 < (√k)⁻¹ := by positivity
  let Q := P.scale hs.le
  have hQ : Q.Independent := h.scale hs
  have vQ : Q.var 1 = ((√k)⁻¹)^2 := by simp [Q, Family.var_scale, v]
  have vQn (n : ℕ) : Q.var (n*k) = n := by
    rw [Q.variance, vQ, inv_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
    field_simp
  have law (n) : (Q.flag (n*k)).law = ((P.cloud h v).batch k n : Measure ℝ) :=
    ((P.flag (n*k)).realizes.scale hs.le).law
  have he : 0 < ε := by linarith
  obtain ⟨R,p⟩ := Album.realizing Q
  suffices ∀ᶠ i in U.f, ∀ n ≤ N, Batch.Row k N n ε (A i).checks (R.sample i).F by
    obtain ⟨i,hx,hr⟩ := (X.pos.and this).exists
    exact ⟨i,R.sample i,hx,hr⟩
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun n hn => ?_
  unfold Batch.Row
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
  · refine ((p (n*k)).pass.levy (gaussianReal 0 n)).eventually_le_const ?_
    rw [law]
    exact (fine n hn).1
  · refine ((p.cost (n*k)).sub_const (n : ℝ)).abs.eventually_le_const ?_
    simpa [vQn] using he
  · refine ((p.left (n*k) 1).d2 (p (n*k+1))).eventually_le_const ?_
    rw [Score.d2_comm, Q.d2_left, vQ, Real.sqrt_sq hs.le]
    exact hsmall
  · exact ((p (n*k+1)).motion (Q.fixed _) (hs.trans hsmall)).mono fun _ hi g hg =>
      hi g (.inl hg)
  · refine (eventually_all_finite (Set.finite_Iic N)).mpr fun m hm => ?_
    refine Eventually.and ?_ (p.add _ _ he)
    refine ((p.left (n*k) (m*k)).pass.pair_levy (p.right _ _).pass _).eventually_le_const ?_
    rw [hQ.pair, law, law]
    exact (fine n hn).2 m hm

theorem solution : Key := by
  intro N ε he
  have ht : Tendsto (fun k : ℕ => (√k)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨k,hk,hs,fine⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually_lt_const (show 0 < ε/3 by positivity)).and
      (Cloud.eventually_fine gustC_nonneg N he))).exists
  refine ⟨k,hk,fun A wind starts => ?_⟩
  obtain ⟨_,P,h,v⟩ := Family.independent starts
  exact realize hk hs P h v (fine _ (P.width h v wind))

end OAI.NumberTheory.Langlands.Separation.FlagSky
