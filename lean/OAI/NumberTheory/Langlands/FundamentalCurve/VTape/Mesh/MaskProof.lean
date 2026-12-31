module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StrongMask
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.MaskSections
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh.CellStep
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.QuotientCapacity

/-! Payout masks from waves: discharge cell supply and control. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh

open ArithmeticIntersections Arith _root_.MeasureTheory TimeGroup
open scoped Ac Analysis.Langlands.Frobenius

variable {R : Arith} [Ambient R]

/-- Capacity tensor upper bound against a cut of bounded slope. -/
def FlatBound (R : Arith) [Ambient R] : Prop :=
  ∀ (B E : R.Bundle) (L : CutTilt B.Cut) (X : B.Cut) (J : E.Cut) (u : ℝ) {w : ℝ},
    E.degree.capacity J w = 0 →
    ((B.tensor E).degree + (L.refMap (tRight _).sub).charges).capacity (X.tensor J) u ≤
    (B.degree + L.charges).capacity X (u-w) * rk J

omit [Ambient R] in
private lemma rectangle : Rectangle R := by
  intro B E U J d e hu hj
  have hu' : B.Rational U := Bundle.d_ne_bot.mp (by rw [hu]; simp)
  have hj' : E.Rational J := Bundle.d_ne_bot.mp (by rw [hj]; simp)
  rw [Bundle.d_tensor hu' hj', hu, hj, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  rfl

private lemma pay_reward (B : R.Bundle) (L : CutTilt B.Cut) (u : ℝ) (X : B.Cut) :
    pay B L u X = B.degree.reward u X + ↑(-L.charge X) := by
  rw [pay_eq, Degree.reward, add_assoc, ← EReal.coe_add]
  rfl

private lemma pay_exact {A B C : R.Bundle} {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
    (h : Bundle.SES A B C i p)
    (L : CutTilt B.Cut) (u : ℝ) (U : B.Cut) :
    pay B L u U ≤ pay B L u (U ⊓ p.ker) + C.degree.reward u (p.push U) := by
  rw [pay_reward, pay_reward]
  conv_rhs => rw [add_right_comm]
  exact add_le_add (reward_exact h u U)
    (EReal.coe_le_coe (neg_le_neg (charge_mono _ _ inf_le_left)))

private lemma control [ChargeTensorAPI] (fb : FlatBound R) : Control R where
  rect := rectangle
  cylinder {B E} he X L u := by
    rw [pot, liftL, ((B.tensorLaw_left E).charges L).capacity_neutral
      he.total_zero he.profit_zero, Sb.rk_top]
    exact le_rfl
  sharp {B E J l} hj X C u r hr := by
    rcases hr with rfl | ⟨rfl,rfl⟩
    · refine ((B.tensor E).degree.capacity_mono inf_le_left _).trans ?_
      rw [hj.neutral.capacity_tRight, hj.rank, one_mul, sub_zero]
    · rw [impose,Sb.boxPlus,AF.sub_bot,bot_sup_eq,← Sb.tensor_eq_inf,
        capacity_tensor_flat X hj.cap hj.d]
      exact mul_le_of_le_one_left (Degree.capacity_nonneg ..) (sub_nonneg.mp hj.deficit_nonneg)
  inside {B E} hB {J l} hj {V C T} ht L {u} hu := by
    have q : E.Rational J := Bundle.d_ne_bot.mp (by rw [hj.d]; exact EReal.coe_ne_bot _)
    refine (pay_exact (q.ses.left B) _ _ _).trans ?_
    rw [EReal.coe_add]
    apply add_le_add
    · have hi : T ⊓ (B.gen ◁ₐ J.proj).ker ≤ V.tensor J := by
        rw [ker_proj_right, Sb.tensor_eq_inf]
        exact inf_le_inf (ht.trans inf_le_left) le_rfl
      apply (pay_le _ hi).trans
      rw [mul_comm]
      exact EReal.coe_le_coe (fb B E L V J u hj.cap)
    · have hi : (B.gen ◁ₐ J.proj).push T ≤ (tRight _).sub (V ⊓ C) := by
        rw [Mor.push_le_iff, pull_proj_cyl, Sb.inf_boxPlus]
        exact ht.trans (inf_le_inf le_sup_left le_rfl)
      apply ((B.tensor q.quotBundle).degree.reward_le_capacity u hi).trans
      have hd := hj.d
      rw [q.d_eq_subbundle, EReal.coe_eq_coe_iff] at hd
      have hr : q.quotBundle.rank = 1 - rk J := by
        rw [eq_sub_iff_add_eq, ← hj.rank, add_comm]
        exact q.ses.rank.symm
      refine EReal.coe_le_coe ((capacity_cyl_le hB _ q.quotBundle hu).trans ?_)
      rw [hr]
      apply mul_le_mul_of_nonneg_left _ (rk_nonneg _)
      have hp := quotient_profit q.ses hj.neutral
      rw [hd, neg_neg, mul_comm] at hp
      exact add_le_add hp le_rfl

private lemma supply
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {t : VTape R G} (h : t.Valid)
    {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
    (hw : t.Wave p W a) : Supply t := by
  intro l ε hl hε
  let u := t.k.mult⁻¹
  have hu : 0 < u := inv_pos.mpr h.mult_pos
  have one : t.k.mult * u = 1 := mul_inv_cancel₀ h.mult_pos.ne'
  obtain ⟨N,hN,hq,hm,_,hp,_⟩ := hw.slack hw.zero
    (lt_min hu (div_pos hε h.mult_pos))
  have hn : 0 < N.moment := by
    have pos (x : TimeGroup G) := mul_pos (Real.exp_pos x.1.toAdd) (hp x)
    unfold LProfile.moment
    have hs : Function.support (fun x => Real.exp x.1.toAdd * N x) = Set.univ :=
      Set.eq_univ_of_forall (fun x => (pos x).ne')
    rw [integral_pos_iff_support_of_nonneg (fun x => (pos x).le) N.integrable_weight, hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  let P := N.right (.ofAdd (Real.log (l / N.moment)), 1)
  have hP : W P := hw.right hN _
  have hq' : P.coord p = 0 := by simp [P,hq]
  have hm' : P.mass < min u (ε / t.k.mult) := by simpa only [P,LProfile.mass_right] using hm
  have hl' : P.moment = l :=
    (N.moment_right _).trans (show Real.exp (Real.log _) * _ = _ by
      rw [Real.exp_log (div_pos hl hn), div_mul_cancel₀ _ hn.ne'])
  obtain ⟨hm₀,hmε⟩ := lt_min_iff.mp hm'
  have hr := h.rk_kernel hu.le P
  rw [max_eq_left (sub_nonneg.mpr hm₀.le)] at hr
  refine ⟨t.k.T u, t.kernel u P,
    ⟨h.neutral hu.le, (h.ranks.source.rank hu.le).trans one, ?_, ?_⟩, ?_,
    h.core_kernel hu.le P⟩
  · rw [hw.d_kernel hP hm₀, hr, hl', hq', norm_zero]
    ring_nf
  · rw [← hl', h.capacity_moment hu.le]
  · rw [hr, mul_sub, one, sub_sub_cancel]
    exact ((lt_div_iff₀' h.mult_pos).mp hmε).le

theorem strongMaskGeometry [KernelAPI] [ChargeTensorAPI]
    (fb : ∀ (R : Arith) [Ambient R], FlatBound R) :
    StrongMaskGeometry where
  hasMasksStrong := by
    intros; rename_i ht _ _ _ hw
    have h := valid ht
    have hs := Supply.hasSteps (control (fb _)) (supply h hw)
    intro w hw ε he
    obtain ⟨m,hm⟩ := hs.exists_candidate h hw he
    refine ⟨m,h.maskLaws hw hm,?_⟩
    intro B hB X hX a b ha hab hb
    have hi : ∀ p ∈ [⟨a,b,⊥⟩], B.Clear (MaskJob.target p) := by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact B.degree.bot
    obtain ⟨hc,hl⟩ := h.locus_sections hw m hm.neutral hm.core hB hX hi
    rw [hl,h.sect.rk_sections hw hc,mul_div_cancel_left₀ _ h.mult_pos.ne']
    exact hm.sharp X ha hab hb

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh
