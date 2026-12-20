module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Density

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

open scoped Pointwise

variable {G Γ : Type} [TopologicalSpace G]

/-- Discreteness, including finite multiplicity. -/
def Thin (w : Γ → G) : Prop := ∀ ⦃K⦄, IsCompact K → (w ⁻¹' K).Finite

theorem Thin.summable [Group G] [IsTopologicalGroup G] {w : Γ → G} (h : Thin w)
    {E : Type} [AddCommMonoid E] [TopologicalSpace E] {f : G → E}
    (s : HasCompactSupport f) (x) :
    Summable (fun γ => f (w γ * x)) := by
  apply summable_of_hasFiniteSupport
  exact (h (s.comp_homeomorph (Homeomorph.mulRight x)).isCompact).subset
    fun _ hx => subset_tsupport _ hx

variable [CommGroup G] [IsTopologicalGroup G]

theorem Thin.curtain [Group Γ] [LocallyCompactSpace G] [T2Space G] {w : Γ →* G}
    (h : Thin w) {K} (k : IsCompact K) (covers : ∀ x, ∃ γ, w γ * x ∈ K) :
    ∃ b, Curtain w b := by
  obtain ⟨f,e,s,_,p⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen k isOpen_univ (subset_univ _)
  have fs : HasCompactSupport f := s
  let D x := ∑' γ, f (w γ * x)
  have per (γ x) : D (w γ * x) = D x := by
    simpa [D,mul_assoc] using (Equiv.mulRight γ).tsum_eq (fun t => f (w t * x))
  have pos (x) : 0 < D x := by
    obtain ⟨γ,hγ⟩ := covers x
    calc
      _ < f (w γ * x) := by rw [e hγ]; exact one_pos
      _ ≤ D x := (h.summable fs x).le_tsum γ fun _ _ => (p _).1
  have cont : Continuous D := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨C,c,hx⟩ := exists_compact_mem_nhds x
    have fin := h (s.mul c.inv)
    have loc : Continuous fun y => ∑ γ ∈ fin.toFinset, f (w γ * y) := by fun_prop
    refine loc.continuousAt.congr ?_
    filter_upwards [hx] with y hy
    exact (tsum_eq_sum fun γ hγ => not_not.mp fun hn =>
      hγ (fin.mem_toFinset.mpr ⟨_, subset_tsupport _ hn,
        y⁻¹, inv_mem_inv.mpr hy, mul_inv_cancel_right ..⟩)).symm
  let v x := f x * (D x)⁻¹
  have vc : Continuous v := f.continuous.mul (cont.inv₀ fun x => (pos x).ne')
  have vs : HasCompactSupport v := fs.mul_right
  refine ⟨⟨⟨_,Complex.continuous_ofReal.comp vc⟩, vs.comp_left Complex.ofReal_zero⟩,
    fun x => ?_⟩
  rw [← Complex.ofReal_one]
  refine Complex.hasSum_ofReal.mpr ?_
  change HasSum (fun γ => f (w γ * x) * (D (w γ * x))⁻¹) _
  simp_rw [per]
  rw [← mul_inv_cancel₀ (pos x).ne']
  exact (h.summable fs x).hasSum.mul_right _

theorem Curtain.transfer {Δ : Type} {v : Δ → G} {w : Γ → G}
    {b} (hb : Curtain w b)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {n : ℕ} (t : Fin n → G) (f : Δ × Fin n → Γ) (hf : Function.Bijective f)
    (eq : ∀ d i, w (f (d,i)) = t i * v d) :
    ∃ a, Curtain v a ∧ (∫ x, a x ∂μ) = n * ∫ x, b x ∂μ := by
  let c (i) : C_c(G, ℂ) :=
    ⟨⟨fun x => b (t i * x), by fun_prop⟩, b.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft (t i))⟩
  let a := ∑ i, c i
  have arg (x) : a x = ∑ i, c i x := by simp [a]
  refine ⟨a,fun x => ?_, ?_⟩
  · have h := (Equiv.ofBijective f hf).hasSum_iff.mpr (hb x)
    change HasSum (fun y => b (w (f y) * x)) 1 at h
    exact h.prod_fiberwise fun d => by
      simp only [eq,mul_assoc,arg]
      exact hasSum_fintype _
  · have int (i) : (∫ x, c i x ∂μ) = ∫ x, b x ∂μ := integral_mul_left_eq_self b (t i)
    simp_rw [arg]
    rw [integral_finsetSum _ fun i _ => (c i).integrable]
    simp [int]

end OAI.NumberTheory.RankCircuits.LT.Geo
