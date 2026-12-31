module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Beat.Bark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Thin

/-!
# Short concentrated slices hit invariant vectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open _root_.MeasureTheory TimeGroup Set Filter
open scoped Topology InnerProductSpace

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G]
variable {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H]

/-- Crop a calendar to the positive region of f, controlling only a quotient label. -/
lemma crop [Meshes] (p : G →ₜ* H) {f : TimeGroup G → ℝ} (cf : Continuous f)
    (pos : ∀ x, p x = 1 → 0 < f (1,x)) {r : ℝ} (hr : 0 < r) :
    ∃ b : Beat, b.t ≤ r ∧ ∃ e : Set H, Thin e ∧
      0 < (b.bark (p ⁻¹' e)).mass ∧
      ∀ z, b.bark (p ⁻¹' e) z ≠ 0 → 0 < f z := by
  let g : TimeGroup G → ℝ × H := fun z => (z.1.toAdd,p z.2)
  let I : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Icc 0 1
  let bad := g '' ((I ×ˢ univ) ∩ {z | f z ≤ 0})
  have k : IsCompact I := show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc
  have c : Continuous g := continuous_fst.prodMk (p.continuous.comp continuous_snd)
  have l : IsClosed bad := (((k.prod isCompact_univ).inter_right
    (isClosed_le cf continuous_const)).image c).isClosed
  have h : (0,1) ∈ badᶜ := by
    rintro ⟨⟨t,x⟩,⟨_,y⟩,q⟩
    obtain ⟨a,b⟩ := Prod.mk.inj q
    have : t = 1 := a
    subst t
    exact (pos x b).not_ge y
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp (l.isOpen_compl.mem_nhds h)
  obtain ⟨e,t,o,m,w⟩ := Thin.basis hB
  obtain ⟨a,pa,k⟩ := Metric.mem_nhds_iff.mp hA
  let s := min (min 1 r) (min a (Real.log 2))
  have ps : 0 < s := lt_min (lt_min zero_lt_one hr)
    (lt_min pa (Real.log_pos (by norm_num)))
  obtain ⟨b,pb,l⟩ := exists_between ps
  obtain ⟨⟨u,v⟩,⟨x,y⟩⟩ : (b < 1 ∧ b < r) ∧ (b < a ∧ b < Real.log 2) := by simpa [s] using l
  let d : Beat := ⟨b,pb,u.le,y⟩
  have op : IsOpen (p ⁻¹' e) := o.preimage p.continuous
  have h : 1 ∈ p ⁻¹' e := by simpa
  refine ⟨d,v.le,e,t,?_,?_⟩
  · rw [Beat.mass _ op.measurableSet]
    exact mul_pos pb (ENNReal.toReal_pos (op.measure_pos _ ⟨_,h⟩).ne' (by finiteness))
  · intro z nz
    obtain ⟨⟨hz,le⟩,kz,_⟩ := d.one op.measurableSet nz
    have fz : g z ∈ badᶜ :=
      sub ⟨k (by
        change dist z.1.toAdd 0 < a
        rw [Real.dist_eq, sub_zero, abs_of_pos hz]; exact le.trans_lt x),w kz⟩
    exact lt_of_not_ge fun q => fz ⟨_, ⟨⟨⟨hz.le,le.trans u.le⟩,trivial⟩,q⟩,rfl⟩
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

lemma harvest {m : Profile G} (p : 0 < m.mass)
    {f : TimeGroup G → V} (i : Integrable (fun z => m z • f z) (kappa G))
    (l : V →L[ℝ] ℝ) (k : ∀ z, m z ≠ 0 → 0 < l (f z)) :
    0 < l (∫ z, m z • f z ∂kappa G) := by
  have u z (hz : m z ≠ 0) : 0 < l (m z • f z) := by
    rw [map_smul,smul_eq_mul]
    exact mul_pos (lt_of_le_of_ne (m.nonneg _) hz.symm) (k z hz)
  rw [← l.integral_comp_comm i,
    integral_pos_iff_support_of_nonneg ?_ (l.integrable_comp i)]
  · have q := (integral_pos_iff_support_of_nonneg (fun z => m.nonneg z)
      m.integrable).mp p
    exact q.trans_le (measure_mono (fun z hz => (u z hz).ne'))
  · intro z
    change 0 ≤ l (m z • _)
    by_cases hz : m z = 0
    · simp [hz]
    · exact (u z hz).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
