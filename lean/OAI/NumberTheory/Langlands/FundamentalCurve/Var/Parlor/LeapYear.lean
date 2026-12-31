module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Window

/-!
# Recovery by one year of seasons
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

theorem leap_year
    (v : V.Resident)
    (y : Year M J R ε μ H)
    (pδ : 0 < δ) (pr : 0 ≤ r) (small : δ*r ≤ H)
    (safe : 0 < 1 - Fintype.card J.pos * (δ*r))
    (seen : P.Seen α) (quo : P.Quoted x α K)
    (i : ι → C) (j : J.pos → C) (hx : M.Split i j x)
    (B : Book g ι m) (ht : D.Formula T) (hu : D.Formula U)
    (top : rk (P.view B T) + 2*μ*len N E ≤ u)
    (bot : l ≤ D.mass U (ModeShift B.X (B.aim*x) (δ/(1-ε))) -
      (1+μ)*(gap (P.view B U) (P.view B T)*ceilingFee J H) - 2*μ*len N E)
    (high : rk (P.view B T) +
      (δ * forecast J δ H r (P.charge x r r α) K - rk α +
        gap α (P.view B T) * ceilingFee J H) + 5*μ*len N E <
      (δ/(1-ε) - δ/R) * w) :
    Nonempty (D.Leap B.p B.c (i ∘ B.pos) j B.X (B.aim*x) U l u w) := by
  obtain ⟨n,hn,hn',hs⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop ⌈H⌉₊).and (y.seasons B.stack B.legal (B.aim*x) V δ))).exists
  obtain ⟨c⟩ := v.toRegulated.coil J pδ hn
  rw [P.rk_view B ht] at top high
  rw [← lt_sub_iff_add_lt,← lt_sub_iff_add_lt'] at high
  obtain ⟨q,⟨s⟩,hw⟩ := ((hs c).and (seen_window v.toRegulated c pr small safe
    (Nat.ceil_le.mp hn') B ht seen quo high)).exists
  obtain ⟨b⟩ := v.stamp q (1+H/n)
  rw [← gap_view B hu ht] at bot
  have sp : M.Split (i ∘ B.pos) i B.aim :=
    fun a b e => B.split_aim a b (ne_of_apply_ne i e)
  refine s.soar b B.stack ht hu (fun a b e => B.split_X a b (ne_of_apply_ne i e))
    (sp.mul hx) top bot ?_
  linarith only [hw b]

variable (P) in
/-- Spring on split extended book, starting at an anchor Plain in given test set. -/
def Recover (x : M.Rect ι J.pos) (i : ι → C) (j : J.pos → C)
    (test : L → Prop) (l u w : ℝ) :=
  ∃ m, ∃ B : Book g ι m, ∃ U, D.Formula U ∧ test (P.view B U) ∧
    Nonempty (D.Leap B.p B.c (i ∘ B.pos) j B.X (B.aim*x) U l u w)

omit [MetricSpace L] [RankMetric L] [GrowthTheorem] [PriceTheorem] in
private lemma rebase {B : Book g ι m} {B' : Book g ι d}
    {e} (he : B.Into B' e) (hu : D.Formula U) {z} (pz : 0 ≤ z)
    (x : M.Rect ι J.pos) :
    D.mass (U.extend e) (ModeShift B'.X (B'.aim*x) z) =
      D.mass U (ModeShift B.X (B.aim*x) z) := by
  rw [(B'.legal.mode _ pz).mass_extend he.free hu]
  exact congrArg _ (show ModeShift (B'.X.submatrix e.a e.a)
    ((B'.aim*x).submatrix e.a id) z = _ by rw [he.X,he.link])

lemma recover_year
    (v : V.Resident)
    (y : Year M J R ε μ H)
    (pδ : 0 < δ) (pr : 0 ≤ r) (small : δ*r ≤ H)
    (safe : 0 < 1 - Fintype.card J.pos * (δ*r))
    (seen : P.Seen α) (quo : P.Quoted x α K)
    (i : ι → C) (j : J.pos → C) (hx : M.Split i j x)
    {test : L → Prop}
    (B : Book g ι m) (hu : D.Formula U) (tu : test (P.view B U))
    (top : rk α + 2*μ*len N E < u)
    (bot : l < D.mass U (ModeShift B.X (B.aim*x) (δ/(1-ε))) -
      (1+μ)*(gap (P.view B U) α*ceilingFee J H) - 2*μ*len N E)
    (high : δ * forecast J δ H r (P.charge x r r α) K + 5*μ*len N E <
      (δ/(1-ε) - δ/R) * w) :
    P.Recover x i j test l u w := by
  let f (β : L) := rk β + 2*μ*len N E
  let g (β : L) := D.mass U (ModeShift B.X (B.aim*x) (δ/(1-ε))) -
      (1+μ)*(gap (P.view B U) β*ceilingFee J H) - 2*μ*len N E
  let h (β : L) := rk β + (δ * forecast J δ H r (P.charge x r r α) K - rk α +
        gap α β * ceilingFee J H) + 5*μ*len N E
  have cf : Continuous f := continuous_rk.add continuous_const
  have cg : Continuous g := (continuous_const.sub
    (continuous_const.mul ((gap_const _).mul continuous_const))).sub continuous_const
  have ch : Continuous h := (continuous_rk.add
    (continuous_const.add ((gap_const _).mul continuous_const))).add continuous_const
  have hp : h α < (δ/(1-ε) - δ/R) * w := by simpa [h] using high
  obtain ⟨d,B',e,he,T,ht,hf,hg,hh⟩ := seen.more B (show
    ∀ᶠ β in 𝓝 α, f β < u ∧ l < g β ∧ h β < _ from
    (cf.continuousAt.eventually (gt_mem_nhds top)).and
      ((cg.continuousAt.eventually (lt_mem_nhds bot)).and
        (ch.continuousAt.eventually (gt_mem_nhds hp))))
  refine ⟨_,B',_,hu.extend e,(P.extend he U).symm ▸ tu,
    leap_year v y pδ pr small safe seen quo i j hx B' ht (hu.extend e) hf.le ?_ hh⟩
  rw [P.extend he,rebase he hu (div_nonneg pδ.le y.ep'.le)]
  exact hg.le

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
