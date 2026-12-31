module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Spark
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LeakStamp
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# From spark to leakage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r s : Reed A) {X : B.R.N}

open _root_.Topology Filter

omit [A.Valid] [B.R.NeutralTensor] in
theorem native_approx {q : LieQuotient T.K} {p} (hp : Native q p) :
    ∃ D, Native q D ∧ p ≤ D ∧ ∃ a : ℕ → Profile T.K,
      (∀ n, Native q (a n)) ∧ (∀ n, a n ≤ D) ∧ (∀ n, Continuous (a n)) ∧
        Tendsto a atTop (𝓝 p) := by
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨D,hD,a,h,ha,l⟩ := continuous_approx p
  exact ⟨_, native q D, (inflate_le q).mpr hD, fun n => inflate q (a n),
    fun n => native q _, fun n => (inflate_le q).mpr (h n),
    fun n => (ha n).comp (TimeGroup.map q.proj).continuous,
    ((isometry_inflate q).continuous.tendsto p).comp l⟩

omit [A.Valid] in
theorem turn_continuous (D : Profile T.K) :
    ContinuousOn (r.turn s) (Set.Iic D) := by
  by_cases h : r.y = s.y
  · have k : r.turn s = id := by funext p; simp [turn,h]
    rw [k]
    exact continuousOn_id
  · have k : r.turn s = Profile.dual := by funext p; simp [turn,h]
    rw [k]
    apply (Profile.continuousOn_dual D.hasCompactSupport).mono
    intro f hf x hx
    have i : 0 < D x := lt_of_lt_of_le (lt_of_le_of_ne (f.nonneg_apply x) (Ne.symm hx))
      ((show f ≤ D from hf) x)
    exact subset_tsupport D i.ne'

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [s.DL] [s.M.R.IsDense] [s.M.R.FormComplete] [r.Stamped] [r.M.R.IsDense]
  [A.Unit] [LevelSourceAPI] [r.Spark s]
  {q : LieQuotient T.K} {p : Profile T.K} {w : NNReal}

theorem margin_loss (hp : Native q p) (hk : Continuous p) (hw : p.mass < w)
    {c} (hc : Profile.Margin c (r.turn s p)) (X) :
    ∀ᶠ f in drain A,
      r.loss s w f (r.slot p X) (s.slot (r.turn s p) X) ≤
        f.mass * gap (s.slot c X) (s.slot (r.turn s p) X) := by
  filter_upwards [r.dispel_margin s hp hk hw hc X, small A (p.mass_nonneg.trans_lt hw)]
    with f h hf
  have z : r.loss s w f (r.slot p X) (s.slot c X) = 0 := by
    rw [r.loss_eq s w f _ le_rfl, r.stamp_slot_broad hw.le]
    exact gap_eq_zero.mpr (h.trans (r.red_net_le s w f le_rfl))
  rw [← sub_zero (r.loss ..), ← z, ← r.cork_gauze hf,
    ← s.M.gap_cagePan (s.L.bound_slot ..) (s.L.bound_slot ..)]
  exact (s.M.cagePan_bound (s.L.bound_slot ..) _).cost_sub
    (s.M.cagePan_bound (s.L.bound_slot ..) _) _

variable [T.ProductLaws] [s.e.Valid]

theorem clean_continuous (hp : Native q p) (hk : Continuous p) (X) :
    r.Clean s (r.slot p X) (s.slot (r.turn s p) X) := by
  have ht : Continuous (r.turn s p) := by
    unfold turn
    split
    · exact hk
    · have e : p.dual.toFun = fun x => p (x⁻¹) / TimeGroup.scale x := funext fun _ => p.dual_apply _
      rw [e]
      exact (hk.comp continuous_inv).div TimeGroup.continuous_scale
        (fun x => (TimeGroup.scale_pos x).ne')
  refine clean_of_broad (r.woven_slot p X) le_rfl p.mass fun w hw =>
    dry_of_lt (s.L.bound_slot ..) fun ε he => ?_
  have h : Continuous (fun c => gap (s.slot c X) (s.slot (r.turn s p) X)) :=
    continuous_gap.comp ((s.L.continuous_slot _).prodMk continuous_const)
  have le := h.tendsto (r.turn s p)
  rw [gap_self] at le
  obtain ⟨δ,hd,t⟩ := Metric.mem_nhds_iff.mp (le (gt_mem_nhds he))
  obtain ⟨c,hc,k⟩ := Profile.exists_margin ht.lowerSemicontinuous hd
  have g : gap (s.slot c X) (s.slot (r.turn s p) X) < ε := t k
  filter_upwards [pos A, r.margin_loss s hp hk hw hc X] with f hf l
  exact (div_lt_iff₀' hf).mpr (l.trans_lt (by gcongr))

variable [r.M.R.FormComplete]

theorem clean_slot (hp : Native q p) (X) :
    r.Clean s (r.slot p X) (s.slot (r.turn s p) X) := by
  obtain ⟨D,hD,hd,a,h,le,ha,l⟩ := native_approx hp
  have yl := (r.turn_continuous s D p hd).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨l, Eventually.of_forall le⟩)
  have lx := ((r.L.continuous_slot (r.M.bundle X)).tendsto _).comp l
  have ly := ((s.L.continuous_slot (s.M.bundle X)).tendsto _).comp yl
  let := r.score s
  exact clean_limit ((r.paired_slot s ⊤ hp X).widen hD hd)
    (fun n => (r.paired_slot s ⊤ (h n) X).widen hD (le n)) lx ly
    (fun n => r.clean_continuous s (h n) (ha n) X)

theorem leak [GammaAPI] : r.Leak s :=
  letI := r.score s
  r.leak_of_slot s (r.clean_slot s)

theorem parity [GammaAPI] [(drain A).NeBot] [r.DL] : r.Parity s :=
  letI := r.score s
  letI := r.leak s
  parity_of_leak

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
