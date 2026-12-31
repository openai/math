module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.LeapYear

/-!
# Choosing recovery parameters
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice
namespace Parlor
open Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}

variable [MetricSpace L] [RankMetric L]
variable {x : M.Rect ι J.pos} {K l u w r : ℝ}
variable {C : Type} [Fintype C]
variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

omit [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] [MetricSpace L] [RankMetric L] in
lemma Quoted.schedule (quo : P.Quoted x α K) (hw : K < w) :
    ∃ R H r, 1 < R ∧ 0 < H ∧ 2*M.a*(R+1) ≤ H ∧ 0 ≤ r ∧
      forecast J 0 H r (P.charge x r r α) K < w - w/R := by
  have pw : 0 < w := quo.nonneg.trans_lt hw
  obtain ⟨R,h1,h2⟩ := exists_gt (max 1 (w/(w-K))) |>.imp (fun _ => max_lt_iff.mp)
  have R0 : 0 < R := by linarith
  have d : K < w - w/R := by
    rw [lt_sub_comm,div_lt_iff₀ R0,mul_comm (w-K)]
    exact (div_lt_iff₀ (sub_pos.mpr hw)).mp h2
  let H := 2*M.a*(R+1)
  have p := Real.exp_pos (Fintype.card J.pos * H)
  change 0 < ceilingFee J H at p
  obtain ⟨r,hr,h⟩ := quo.tight (K - (w - w/R - K)/(ceilingFee J H))
    (sub_lt_self _ (div_pos (sub_pos.mpr d) p))
  refine ⟨R,H,r,h1,by have := M.a_pos; unfold H; positivity,le_rfl,hr,?_⟩
  rw [forecast,zero_mul,mul_zero,sub_zero,div_one]
  rw [sub_lt_comm, lt_div_iff₀ p] at h
  linarith only [h, quo.cap hr hr]

omit [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] in
private lemma small (J : Shape) {R H r K lo w : ℝ}
    (hH : 0 < H) (hm : forecast J 0 H r lo K < w - w/R)
    (z : ℝ) :
    ∀ᶠ δ in 𝓝[>] 0, δ*r ≤ H ∧ 0 < 1 - Fintype.card J.pos * (δ*r) ∧
      δ * forecast J δ H r lo K + 5*δ^2*z < (δ - δ/R)*w := by
  have a : ContinuousAt (fun δ => δ*r) 0 := by fun_prop
  have b : ContinuousAt (fun δ => 1 - Fintype.card J.pos * (δ*r)) 0 := by fun_prop
  have c : ContinuousAt (fun δ => forecast J δ H r lo K + 5*δ*z) 0 := by
    unfold forecast
    fun_prop (disch := simp)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (a.eventually (gt_mem_nhds
    (show 0*r < H by simpa))),nhdsWithin_le_nhds (b.eventually (lt_mem_nhds
    (show 0 < 1 - Fintype.card J.pos * (0*r) by simp))),
    nhdsWithin_le_nhds (c.eventually (gt_mem_nhds
      (show forecast J 0 H r lo K + 5*0*z < w - w/R by simpa)))]
    with δ (p : 0 < δ) (a : δ*r < H) b
      (c : forecast J δ H r lo K + 5*δ*z < w - w/R)
  refine ⟨a.le,b,?_⟩
  have e := mul_lt_mul_of_pos_left c p
  rw [mul_sub, ← mul_div_assoc, mul_div_right_comm] at e
  linarith only [e]

omit [PriceTheorem] [GrowthTheorem] [MetricSpace L] [RankMetric L] in
private lemma nearby (B : Book g ι m) (hu : D.Formula U) (x : M.Rect ι J.pos)
    (top : rk α < u)
    (bot : l < rk (P.view B U) - gap (P.view B U) α * ceilingFee J H) :
    ∀ᶠ δ in 𝓝[>] 0, rk α + 2*δ^2*len N E < u ∧
      ∀ ε ∈ Set.Ioo (0:ℝ) (1/2),
        l < D.mass U (ModeShift B.X (B.aim*x) (δ/(1-ε))) -
          (1+δ^2)*(gap (P.view B U) α*ceilingFee J H) - 2*δ^2*len N E := by
  have a : ContinuousWithinAt (fun δ => rk α + 2*δ^2*len N E) (Set.Ioi 0) 0 := by fun_prop
  let f δ := ModeShift B.X (B.aim*x) (2*δ)
  have f0 : f 0 = B.X := by simp [f,ModeShift]
  have b : ContinuousWithinAt (fun δ => D.mass U (f δ) -
          (1+δ^2)*(gap (P.view B U) α*ceilingFee J H) - 2*δ^2*len N E) (Set.Ioi 0) 0 := by
    have k := ((D.surface.lip hu).continuousOn _ (show D.Legal m (f 0) by
      rw [f0]; exact B.legal)).comp (show ContinuousWithinAt f (Set.Ioi 0) 0 from by
        unfold f ModeShift; fun_prop) (fun _ h => B.legal.mode _ (mul_nonneg (by norm_num) h.le))
    exact (k.sub (by fun_prop)).sub (by fun_prop)
  filter_upwards [self_mem_nhdsWithin, a.tendsto.eventually
      (eventually_lt_nhds (show _ < u by simpa)),
    b.tendsto.eventually (eventually_gt_nhds (show l < _ by
      simpa [f0,← P.rk_view B hu]))] with δ (p : 0 < δ) h k
  refine ⟨h,fun ε he => lt_of_lt_of_le k (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl)⟩
  have q : 0 < 1 - ε := by linarith [he.2]
  refine D.surface.anti hu (B.legal.mode _ (div_pos p q).le) (B.legal.mode _ (by positivity)) ?_
  unfold f ModeShift
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  apply (M.psd_gram _).smul
  rw [sub_nonneg, div_le_iff₀ q]
  nlinarith [he.2]

theorem recover
    (v : V.Resident) (seen : P.Seen α) (quo : P.Quoted x α K)
    (i : ι → C) (j : J.pos → C) (hx : M.Split i j x)
    {test : L → Prop} (openTest : ∀ᶠ β in 𝓝 α, test β)
    (bot : l < rk α) (top : rk α < u) (cost : K < w) :
    P.Recover x i j test l u w := by
  obtain ⟨R,H,r,pR,pH,high,pr,spread⟩ := quo.schedule cost
  have c : ContinuousAt (fun β => rk β - gap β α * ceilingFee J H) α :=
    (continuous_rk.sub ((const_gap _).mul continuous_const)).continuousAt
  obtain ⟨m,B,_,_,U,hu,t,h⟩ := seen.more (.empty _ _) (openTest.and
    (c.eventually (eventually_gt_nhds (show l < _ by simpa))))
  have p : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,pδ,⟨sm,safe,profit⟩,T,L⟩ := (p.and
    ((small _ pH spread (len N E)).and (nearby B hu x top h))).exists
  have pm := pow_pos pδ 2
  have e : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioo 0 (1/2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε,he,tight⟩ := (e.and ((eventually_tight M J pm).filter_mono nhdsWithin_le_nhds)).exists
  have sε : 0 < 1-ε := by linarith [he.2]
  have y : Year M J R ε (δ^2) H :=
    ⟨he.1,sε,by linarith [he.1],pm,
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith [he.2]))
        (mul_nonneg (by norm_num) M.a_pos.le)).trans high,tight⟩
  refine recover_year v y pδ pr sm safe seen quo i j hx B hu t T (L ε he)
    (profit.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub ?_ le_rfl)
      (quo.nonneg.trans cost.le)))
  rw [le_div_iff₀ sε]
  linarith only [mul_pos pδ he.1]

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
