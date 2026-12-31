module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Crawl

/-!
# Near-recovery of loss rate in any PSD motion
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
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
namespace Parlor

variable [MetricSpace L] [RankMetric L] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable {Y Z : M.Sq ι} {β : L}
variable (v : V.Resident)
include v

lemma Clear.upper (h : P.Clear α) (p : M.PSD Y) (top : P.glow Y α < u) :
    ∀ᶠ β in 𝓝 α, P.Clear β → P.glow Y β < u := by
  obtain ⟨x,rfl⟩ := p.gram
  obtain ⟨r,pr,t⟩ := (h.quote_glow v x).tight _ (neg_lt_neg top)
  filter_upwards [(cont_charge x pr pr).continuousAt.eventually (eventually_gt_nhds t)]
    with β t c
  exact neg_lt_neg_iff.mp (t.trans_le ((c.quote_glow v x).cap pr pr))

lemma Clear.tracing (h : P.Clear α) (hw : -P.glow (M.eye _) α < w)
    {test : L → Prop} (o : ∀ᶠ β in 𝓝 α, test β) :
    ∃ β, P.Stroll (M.eye _) w β ∧ test β := by
  cases isEmpty_or_nonempty ι with
  | inr _ =>
    obtain ⟨r,pr,t⟩ := Metric.mem_nhds_iff.mp o
    obtain ⟨β,k,d⟩ := near_trace v h hw (by positivity : 0 < r/5)
    rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)] at d
    exact ⟨_,k,t d⟩
  | inl _ =>
    obtain ⟨β,t,_,B,T,ht,rfl⟩ := mem_closure_iff_nhds.mp h.seen _ o
    refine ⟨_,⟨_,B,T,ht,rfl,Book.walk_iff.mpr (eventually_nhdsWithin_of_forall ?_)⟩,t⟩
    intro z pz
    rw [show z • M.eye ι = 0 from Subsingleton.elim .., Book.swing_zero,sub_self]
    exact mul_nonneg pz.le (le_trans (neg_nonneg.mpr (h.nonpos v M.psd_eye)) hw.le)

lemma Clear.near (h : P.Clear α) (p : M.PSD Y) (hw : -P.glow Y α < w)
    {test : L → Prop} (o : ∀ᶠ β in 𝓝 α, test β) :
    ∃ β, P.Stroll Y w β ∧ test β := by
  obtain ⟨r,pr,d⟩ := M.pd_eye.scaleAbove p
  have t : -P.glow (M.eye _) α < (w - P.glow (r • M.eye _ - Y) α) / r := by
    rw [lt_div_iff₀ pr]
    unfold glow at *
    rw [map_sub,map_smul,smul_eq_mul]
    linarith
  obtain ⟨u,h1,h2⟩ := exists_between t
  rw [lt_div_iff₀ pr,mul_comm,lt_sub_comm] at h2
  obtain ⟨_,⟨_,B,T,ht,rfl,k⟩,ok,c⟩ := h.tracing v h1 (o.and (h.upper v d h2))
  refine ⟨_, ⟨_,B,T,ht,rfl,walk_part (P := P) v ht p d (k.smul pr) ?_⟩, ok⟩
  exact add_lt_of_lt_sub_left (c (P.clear v B ht))

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
