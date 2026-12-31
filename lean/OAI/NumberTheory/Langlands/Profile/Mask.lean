module

import OAI.NumberTheory.Langlands.LieInstance
import OAI.LieTheory.Langlands.Ops
public import OAI.NumberTheory.Langlands.Carrier
import OAI.NumberTheory.Langlands.Profile.GroupRoof
import OAI.NumberTheory.Langlands.BraidSupport

/-!
# Carrier geometry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Profile

open ArithmeticIntersections Filter Function _root_.MeasureTheory Set TimeGroup
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
  {μ : Measure (TimeGroup G)} {b d : Profile G}

structure Mask (b : Profile G) (B : ℕ → Profile G) (μ : Measure (TimeGroup G)) : Prop where
  smooth (n) : IsGroupTest (B n).toFun
  test (n) : (B n).ContactTest
  cover (n) : (B n).Covers b.shadow
  small (n) : (B n).mass < b.mass + 1
  shrink : ShrinksTo (fun n => (B n).shadow) atTop b.shadow
  payment : Tendsto (fun n => ∫ z, B n z ∂μ) atTop (𝓝 (∫ z, b z ∂μ))

theorem ContactTest.mask (hb : b.ContactTest) (hf : FiniteOffOne μ) :
    ∃ B, Mask b B μ := by
  obtain ⟨B,q⟩ := fillsRoofs_groupTest b.isRoof_shadow
  have e : q.roof.profile = b := by ext; exact b.roof_shadow_eq hb.continuous.continuousAt
  have t : ∀ᶠ n in atTop, (B n).ContactTest := by
    filter_upwards [q.eventually_tsupport (isClosed_singleton (x := 1)).isOpen_compl
      (by rintro _ ⟨z,hz,rfl⟩ (hz' : z.1 = 1); exact hb.off (hz' ▸ b.fst_shadow hz))]
      with n hn using ⟨(q.good n).smooth.continuous,fun h => hn h rfl⟩
  have s := q.tendsto_mass
  rw [e] at s
  obtain ⟨k,hk⟩ := eventually_atTop.mp (t.and
    (s.eventually (gt_mem_nhds (lt_add_one b.mass))))
  have go := tendsto_add_atTop_nat k
  refine ⟨fun n => B (n+k),fun n => q.good _,fun n => (hk _ (Nat.le_add_left ..)).1,
    fun n => q.covers _,fun n => (hk _ (Nat.le_add_left ..)).2,
    fun u hu h => go.eventually (q.shrinks u hu h),?_⟩
  have bk := (hk k le_rfl).1
  suffices Tendsto (fun n => ∫ z, B n z ∂μ) atTop (𝓝 (∫ z, b z ∂μ)) from this.comp go
  refine tendsto_integral_filter_of_dominated_convergence (B k)
    (.of_forall fun n => (q.good n).smooth.continuous.aestronglyMeasurable) ?_
    (hf.integrable bk.continuous (B k).hasCompactSupport bk.off) (.of_forall fun z => ?_)
  · filter_upwards [q.eventually_le k] with n hn
    exact .of_forall fun z => ((B n).norm_apply z).trans_le (hn z)
  simpa [e] using q.pointwise z

variable {A B D : Profile G}

omit [Group G] [BorelSpace G] [IsCompactLie G] in
theorem shadow_peak (hb : Continuous b) {z} (hz : z ∈ tsupport b) :
    (z,b z) ∈ b.shadow := by
  have s : support b ⊆ (fun x => (x,b x)) ⁻¹' b.shadow :=
    fun x hx => shadow_mem ((b.nonneg x).lt_of_ne (Ne.symm hx))
  exact closure_minimal s (isClosed_closure.preimage (continuous_id.prodMk hb)) hz

omit [BorelSpace G] in
theorem paired_cover (hb : Continuous b) (hd : Continuous d)
    (hc : B.Covers (grow A.shadow b.shadow))
    (hj : D.Covers (grow A.shadow d.shadow)) :
    (B+D).Covers (grow A.shadow (b+d).shadow) := by
  rw [covers_grow] at *
  intro p hp q hq
  have h := (b+d).le_of_shadow hq ((hb.add hd).continuousAt)
  rw [Profile.add_apply] at h ⊢
  have p0 := A.isRoof_shadow.nonneg hp
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right h (scale_pos _).le)).trans_lt ?_
  rw [add_div]
  have bc : q.1 ∈ tsupport b → p.2 + b q.1 / scale p.1 < B (p.1 * q.1) :=
    fun h => hc p hp _ (shadow_peak hb h)
  have dc : q.1 ∈ tsupport d → p.2 + d q.1 / scale p.1 < D (p.1 * q.1) :=
    fun h => hj p hp _ (shadow_peak hd h)
  have supp : q.1 ∈ tsupport b ∨ q.1 ∈ tsupport d :=
    tsupport_add b d ((b+d).fst_shadow hq)
  by_cases ub : q.1 ∈ tsupport b
  · rw [← add_assoc]
    refine add_lt_add_of_lt_of_le (bc ub) ?_
    by_cases ud : q.1 ∈ tsupport d
    · exact (le_add_of_nonneg_left p0).trans (dc ud).le
    · rw [image_eq_zero_of_notMem_tsupport ud,zero_div]
      exact D.nonneg _
  rw [image_eq_zero_of_notMem_tsupport ub,zero_div,zero_add]
  exact (dc (supp.resolve_left ub)).trans_le (le_add_of_nonneg_left (B.nonneg _))

omit [BorelSpace G] in
theorem durable (hb : B.ContactTest) (h : B.Covers b.shadow) :
    ∃ K ∈ 𝓝 (1,0), B.Covers (grow K b.shadow) := by
  have op : IsOpen {p : TimeGroup G × ℝ | p.2 < B p.1} := isOpen_lt continuous_snd (hb.continuous.comp continuous_fst)
  obtain ⟨K,V,k,_,one,v,s⟩ := generalized_tube_lemma (isCompact_singleton (x := (1,0)))
    b.isRoof_shadow.compact (op.preimage (continuous_rise continuous_fst continuous_snd))
    (by rintro ⟨p,q⟩ ⟨rfl : p = (1,0),hq⟩; simpa [rise_id_left] using h q hq)
  exact ⟨K,k.mem_nhds (one rfl),by rintro _ ⟨p,hp,q,hq,rfl⟩; exact s (a := (p,q)) ⟨hp,v hq⟩⟩

theorem Mask.upper_shrink {X Y : ℕ → Profile G} (q : Mask b Y μ)
    (h : ShrinksTo (fun n => (X n).shadow) atTop {(1,0)}) :
    ShrinksTo (fun n => upper (X n) (Y n)) atTop b.shadow := by
  have s := h.image continuous_reflect
  simp only [← shadow_adjoint,image_singleton] at s
  simp only [reflect,inv_one,mul_zero] at s
  have j := s.grow q.shrink isCompact_singleton b.isRoof_shadow.compact
  exact fun u hu k => j u hu (by
    rintro _ ⟨p,rfl : p = (1,0),z,hz,rfl⟩
    rw [rise_id_left]
    exact k hz)

end OAI.NumberTheory.Langlands.Profile
