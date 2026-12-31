module

public import OAI.NumberTheory.Langlands.Panel.PanelBasic
public import OAI.NumberTheory.Langlands.Ac.Rescale

/-! Two rescalings of a panel: changing length, and changing time. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Panel

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type} [Fintype ι]
variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable (P : Panel Ω C D) (k : ℝ) (h : 0 < k)

/-- Change length. -/
@[instance_reducible]
def rescale : Panel Ω (C.rescale k h) (D.rescale k h) where
  toPanelOps := P.toPanelOps
  rate := P.rate
  rate_nonneg := P.rate_nonneg
  laws := P.laws
  exactJ := P.exactJ
  len_J X := congrArg (k * ·) (P.len_J X)
  rank_proj p x t X :=
    (congrArg (k * ·) (P.rank_proj p x t X)).trans (mul_assoc ..).symm
  rank_pair p x y := by
    obtain ⟨μ,hm,mm,hr⟩ := P.rank_pair p x y
    exact ⟨μ, hm, mm, fun s t X => (congrArg (k * ·) (hr s t X)).trans (mul_assoc ..).symm⟩

@[simp] theorem rate_rescale : (P.rescale k h).rate = P.rate := rfl

theorem slice_rescale (X) (z) (t) :
    (P.rescale k h).slice X z t = P.slice X z t := by
  obtain ⟨ι,_,p,x,rfl⟩ := z.exists_page
  exact (slice_point ..).trans (P.slice_point ..).symm

theorem gauss_retime (p : Page Ω ι) (r x) :
    p.gauss (k^2 * r) x = (p.gauss r x).map (k * ·) := by
  unfold Page.gauss
  rw [gaussianReal_map_const_mul, mul_zero, mul_assoc, Real.toNNReal_mul (sq_nonneg k),
    show (k^2).toNNReal = NNReal.mk _ (sq_nonneg k) from
      NNReal.eq (Real.coe_toNNReal _ (sq_nonneg k))]

/-- Change time by a factor k: multiply all flags by k. -/
@[instance_reducible]
def retime : Panel Ω C D where
  J := P.J
  proj p x t := P.proj p x (t/k)
  gate := P.gate
  rate := k^2 * P.rate
  rate_nonneg := mul_nonneg (sq_nonneg _) P.rate_nonneg
  laws :=
    { idem := fun _ _ _ X => P.laws.idem ..
      lower _ _ _ _ he _ _ hst := P.laws.lower _ _ he ((div_le_div_iff_of_pos_right h).mpr hst)
      comm := fun _ _ _ _ _ X => P.laws.comm ..
      gate_one := P.laws.gate_one
      gate_mul := P.laws.gate_mul
      gate_proj := fun _ _ _ _ X => P.laws.gate_proj .. }
  exactJ := P.exactJ
  len_J := P.len_J
  rank_proj p x t X := by
    refine (P.rank_proj p x (t/k) X).trans ?_
    have he : (k * ·) ⁻¹' Set.Ici t = Set.Ici (t/k) := Set.ext fun _ => (div_le_iff₀' h).symm
    rw [gauss_retime, Measure.real, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Ici, he]
  rank_pair p x y := by
    obtain ⟨μ,hm,mm,hr⟩ := P.rank_pair p x y
    let f (z : ℝ × ℝ) := (k*z.1,k*z.2)
    have mf : Measurable f := by unfold f; fun_prop
    refine ⟨μ.map f, (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance, ?_, ?_⟩
    · rw [integral_map mf.aemeasurable (by fun_prop)]
      simp_rw [show ∀ z, (f z).1 * (f z).2 = k^2 * (z.1 * z.2) by intro; dsimp [f]; ring]
      rw [integral_const_mul, mm, mul_assoc]
    · intro s t X
      refine (hr (s/k) (t/k) X).trans ?_
      have he : f ⁻¹' (Set.Ici s ×ˢ Set.Ici t) = Set.Ici (s/k) ×ˢ Set.Ici (t/k) :=
        Set.ext fun _ => and_congr (div_le_iff₀' h).symm (div_le_iff₀' h).symm
      rw [Measure.real, Measure.real, Measure.map_apply mf
        (measurableSet_Ici.prod measurableSet_Ici), he]

@[simp] theorem rate_retime : (P.retime k h).rate = k^2 * P.rate := rfl

theorem slice_retime (X) (z) (t) :
    (P.retime k h).slice X z t = P.slice X z (t/k) := by
  obtain ⟨ι,_,p,x,rfl⟩ := z.exists_page
  rw [slice_point, slice_point]
  rfl

end OAI.NumberTheory.Langlands.Panel
