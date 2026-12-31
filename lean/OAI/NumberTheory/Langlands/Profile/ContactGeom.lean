module

public import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
public import OAI.NumberTheory.Langlands.Profile.ShadowBasic
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.Analysis.Langlands.ConvCont

/-!
# Geometry for contact inequalities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Profile
open Set Function _root_.MeasureTheory TimeGroup Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

local notation "Z" => TimeGroup G

theorem continuous_interaction₀ (A B : Profile G) :
    Continuous (A.interaction B) := by
  rw [interaction_eq_mulConv]
  exact A.adjoint.isSignal.continuous_mulConv B.isSignal

/-- Upper contact heights for thin first profiles are bounded by normalized interaction
plus a small absolute error. No separation needed. -/
theorem thin_pressure (B : Profile G) (hb : Continuous B) (p : Z) {δ : ℝ} (hd : 0 < δ) :
    ∃ U ∈ 𝓝 p, ∃ h : ℝ, 0 < h ∧ ∀ A : Profile G, support A ⊆ U → (∀ x, A x ≤ h) →
    ∀ w ∈ upper A B, w.2 * A.mass ≤ A.interaction B w.1 + δ * A.mass := by
  let S := {t : (Z × (Z × ℝ)) × Z |
    scale t.1.2.1 * (t.1.2.2 + B t.2)
      < scale t.1.1 * B (t.1.1 * (t.1.2.1⁻¹ * t.2)) + δ}
  have os : IsOpen S := isOpen_lt (by fun_prop) (by fun_prop)
  have sub : {(p, p, (0:ℝ))} ×ˢ (tsupport B) ⊆ S := by
    rintro ⟨t, b⟩ ⟨rfl : t = (p, p, 0), -⟩
    simp only [S, mem_ofPred_eq, mul_inv_cancel_left, zero_add, lt_add_iff_pos_right, hd]
  obtain ⟨Q, T, oQ, _, hq, ht, qs⟩ := generalized_tube_lemma isCompact_singleton
    B.hasCompactSupport os sub
  obtain ⟨V, D, oV, oD, v, d, vq⟩ := isOpen_prod_iff.mp oQ p (p, 0) (hq rfl)
  obtain ⟨W', J, oW, oJ, w, j, wd⟩ := isOpen_prod_iff.mp oD p 0 d
  obtain ⟨W, wn, cW, ww⟩ := exists_mem_nhds_isClosed_subset (oW.mem_nhds w)
  have mJ : J ∩ Ioi (0:ℝ) ∈ 𝓝[>] 0 := Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (oJ.mem_nhds j)) self_mem_nhdsWithin
  obtain ⟨h, jh, ph⟩ := Filter.nonempty_of_mem mJ
  refine ⟨V ∩ W, Filter.inter_mem (oV.mem_nhds v) wn, h, ph, ?_⟩
  intro A su low z uz
  rcases (mem_upper _ _).mp uz with ⟨a, au, b, bu, rfl⟩
  have aw : a.1 ∈ W' := ww (closure_minimal (su.trans inter_subset_right) cW
    (fst_shadow _ au))
  have ah : a.2 ≤ h := closure_minimal (show A.subgraph ⊆ {t | t.2 ≤ h} from
    fun t ht => ht.2.2.trans (low _)) (isClosed_le continuous_snd continuous_const) au
  have bh : b.2 ≤ B b.1 := le_of_shadow B bu hb.continuousAt
  let t := a.1⁻¹ * b.1
  let m := scale a.1 * (a.2 + b.2)
  change m * A.mass ≤ A.interaction B t + δ * A.mass
  unfold mass interaction
  have ij := A.integrable_interaction_row B t
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ij (A.integrable.const_mul δ)]
  refine integral_mono (A.integrable.const_mul _) (ij.add (A.integrable.const_mul _)) ?_
  intro x
  change m * A x ≤ A x * scale x * B (x * t) + δ * A x
  rcases (A.nonneg_apply x).eq_or_lt with ha|ha
  · rw [← ha]
    simp only [mul_zero, zero_mul, add_zero, le_refl]
  have sux : x ∈ V := (su ha.ne').1
  have k : m ≤ scale x * B (x * t) + δ :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add ah bh) (scale_pos _).le) (le_of_lt <|
      qs (a := ((x, a.1, h), b.1))
        ⟨vq ⟨sux, wd ⟨aw, jh⟩⟩, ht (fst_shadow _ bu)⟩)
  exact (mul_le_mul_of_nonneg_right k ha.le).trans_eq (by ring)


open scoped Pointwise

/-- Interaction integral with a narrow first profile. -/
theorem thin_integral {μ : Measure Z} (hμ : FiniteOffOne μ)
    (B : Profile G) (hb : Continuous B) (hb1 : 1 ∉ tsupport B)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 1, ∀ A : Profile G, support A ⊆ U →
      ‖(∫ z, A.interaction B z ∂μ) - A.mass * ∫ z, B z ∂μ‖ ≤ A.mass * ε := by
  obtain ⟨V, kv, vn, vb⟩ := exists_compact_subset (isClosed_tsupport B).isOpen_compl hb1
  let K := V⁻¹ * tsupport B
  have kk : IsCompact K := kv.inv.mul B.hasCompactSupport
  have k1 : 1 ∉ K := by
    rintro ⟨a, ha, b, bh, ab⟩
    exact vb (mem_inv.mp ha) ((inv_eq_of_mul_eq_one_right ab) ▸ bh)
  obtain ⟨δ, hd, de⟩ : ∃ δ, 0 < δ ∧ μ.real K * δ ≤ ε := by
    have h : {x | μ.real K * x ≤ ε} ∈ 𝓝[>] 0 :=
      mem_nhdsWithin_of_mem_nhds
        ((continuousAt_const.mul continuousAt_id).eventually
          (ge_mem_nhds (show μ.real K * id 0 < ε by rwa [id_eq, mul_zero])))
    exact Filter.nonempty_of_mem (Filter.inter_mem (self_mem_nhdsWithin (s := Ioi 0)) h)
  have so : IsOpen {p : Z × Z | ‖scale p.1 * B (p.1 * p.2) - B p.2‖ < δ} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨U, W, ou, _, u1, kw, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : Z))) kk so (by
      rintro ⟨a, z⟩ ⟨rfl : a = 1, -⟩
      simpa only [mem_ofPred_eq, scale_one, one_mul, sub_self, norm_zero])
  refine ⟨U ∩ V, Filter.inter_mem (ou.mem_nhds (u1 rfl))
    (mem_interior_iff_mem_nhds.mp vn), ?_⟩
  intro A ha
  have sp : tsupport (A.interaction B) ⊆ K :=
    (A.tsupport_interaction B).trans (mul_subset_mul (inv_subset_inv.mpr
      (closure_minimal (ha.trans inter_subset_right) kv.isClosed)) (Subset.refl _))
  have ki := hμ.integrable (A.continuous_interaction₀ B)
    (A.hasCompactSupport_interaction B) (fun x => k1 (sp x))
  have bi := (hμ.integrable hb B.hasCompactSupport hb1).const_mul A.mass
  rw [← integral_const_mul, ← integral_sub ki bi]
  have eq : Function.support (fun z => A.interaction B z - A.mass * B z) ⊆ K := by
    intro z hz
    by_cases hz' : B z = 0
    · rw [mem_support, hz', mul_zero, sub_zero] at hz
      exact sp (subset_tsupport _ hz)
    · exact ⟨1, mem_inv.mpr (by rw [inv_one]; exact interior_subset vn), z,
        subset_tsupport _ hz', one_mul _⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := μ)
    (fun z hz => not_ne_iff.mp (fun h => hz (eq h)))]
  have ke : A.mass * δ * μ.real K ≤ A.mass * ε := by
    rw [mul_assoc, mul_comm δ]
    exact mul_le_mul_of_nonneg_left de (integral_nonneg A.nonneg)
  refine (norm_setIntegral_le_of_norm_le_const (hμ.lt_top kk k1) ?_).trans ke
  intro z zk
  rw [interaction, mass, ← integral_mul_const, ← integral_mul_const,
    ← integral_sub (A.integrable_interaction_row B z) (A.integrable.mul_const _)]
  refine norm_integral_le_of_norm_le (A.integrable.mul_const _)
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖A x * scale x * B (x * z) - A x * B z‖ ≤ A x * δ
  rw [mul_assoc, ← mul_sub, norm_mul, A.norm_apply]
  by_cases hx : A x = 0
  · rw [hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (le_of_lt (h (a := (x, z))
      ⟨(ha hx).1, kw zk⟩)) (A.nonneg x)

end OAI.NumberTheory.Langlands.Profile
