module

public import OAI.NumberTheory.Langlands.WeightMonodromy.J

/-!
# More on polynomial tests

Bridge from the manuscript hypotheses (in particular little-oh valuation
control). Identification with actual left translations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chorus

open _root_.Filter Asymptotics Module

section

variable {F : Type} [Field F] [NumberField F]
  {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {I I' : Type} [Fintype I] [Fintype I']
  {c : Chorus (QpBar p) (AbsGal F) I} {ι : AlgClosure ℚ →+* QpBar p}
  {c' : Chorus (QpBar p') (AbsGal F) I'} {ι' : AlgClosure ℚ →+* QpBar p'}

theorem polyMatches_of_little {l : Filter (FinPlace F)}
    {E : IntermediateField ℚ (AlgClosure ℚ)} [FiniteDimensional ℚ E]
    (t : FinPlace F → E) (m : FinPlace F → ℕ) {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (little : (fun v => Real.log (m v)) =o[l] (fun v => Real.log (v.q : ℝ)))
    (values : ∀ᶠ v in l, c.char v.aFrob = ι (t v) ∧ c'.char v.aFrob = ι' (t v) ∧
      (∀ σ : E →+* ℂ, ‖σ (t v)‖ ≤ C * (v.q : ℝ) ^ β) ∧
      0 < m v ∧ IsIntegral ℤ (m v * t v)) :
    c.PolyMatches ι c' ι' l := by
  refine ⟨E, ‹_›, β+1,C+1,by positivity,by positivity,?_⟩
  filter_upwards [little.bound one_pos, values] with v lm ⟨a,b,bd,pos,integral⟩
  have q : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have q0 := zero_lt_one.trans q
  have le : (m v : ℝ) ≤ v.q := by
    rw [← Real.log_le_log_iff (by positivity) q0]
    simpa [Real.norm_eq_abs, abs_of_pos (Real.log_pos q)] using (le_abs_self _).trans lm
  rw [Real.rpow_add q0, Real.rpow_one, ← mul_assoc]
  refine ⟨t v,(t v).property,a,b,m v,pos,le.trans ?_,?_,?_⟩
  · exact le_mul_of_one_le_left q0.le (one_le_mul_of_one_le_of_one_le
      (by linarith) (Real.one_le_rpow q.le hβ))
  · simpa using integral.map (E.val.restrictScalars ℤ)
  have z : AllNormLe (m v * t v) ((C+1) * (v.q : ℝ) ^ β * v.q) := by
    rw [allNormLe_iff]
    intro σ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
    refine mul_le_mul ((bd σ).trans ?_) le (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simpa using (allNormLe_map_iff E.val).mpr z

end

open Submodule

variable {k G I : Type} [Field k] [Group G] [Fintype I]

def rowSpan (c : Chorus k G I) : Submodule k (G → k) :=
  span k (Set.range fun h g => c.char (h * g⁻¹))

theorem Full.equiv_rowSpan {c : Chorus k G I} (hc : c.Full) :
    ∃ e : c.translations ≃ₗ[k] c.rowSpan,
      ∀ g x y, (e (c.translations.ρ g x)).val y = (e x).val (g⁻¹ * y) := by
  classical
  let R (g : G) (i : I) := (c.V i).ρ g
  let t : (∀ i, End k (c.V i)) →ₗ[k] k :=
    ∑ i, c.a i • ((LinearMap.trace k (c.V i)).comp (LinearMap.proj i))
  have ht x : t x = ∑ i, c.a i * LinearMap.trace k (c.V i) (x i) := LinearMap.sum_apply ..
  have sym x y : t (x*y) = t (y*x) := by
    rw [ht, ht]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.trace_comp_comm' _ _)
  let f := LinearMap.pi fun g => t.comp (LinearMap.mulLeft k (R g⁻¹))
  have fm g x : f x g = t (R g⁻¹ * x) := rfl
  have entry h : f (R h) = fun g => c.char (h * g⁻¹) := by
    funext g
    rw [fm,sym,ht]
    simp [Pi.mul_apply, R, Chorus.char, FRep.char]
  have range : LinearMap.range f = c.rowSpan := by
    rw [LinearMap.range_eq_map, ← hc.density, map_span, ← Set.range_comp]
    exact congrArg (fun e => span k (Set.range e)) (funext entry)
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
    have ker : ⊤ ≤ LinearMap.ker (t.comp (LinearMap.mulRight k x)) := by
      rw [← hc.density]
      refine span_le.mpr ?_
      rintro _ ⟨g,rfl⟩
      have a := (fm g⁻¹ x).symm
      rw [inv_inv, hx] at a
      exact LinearMap.mem_ker.mpr a
    funext i
    have vanish b : LinearMap.trace k (c.V i) (b * x i) = 0 := by
      have h : t (Pi.single i b * x) = 0 :=
        LinearMap.mem_ker.mp (ker mem_top)
      rw [ht, Finset.sum_eq_single i] at h
      · rw [Pi.mul_apply, Pi.single_eq_same] at h
        exact (mul_eq_zero.mp h).resolve_left (hc.ne i)
      · intro j _ ne
        rw [Pi.mul_apply, Pi.single_eq_of_ne ne, zero_mul, map_zero, mul_zero]
      · simp
    -- Trace is nondegenerate (as in Rows.Exists).
    apply LinearMap.ext
    intro v
    let b := finBasis k (c.V i)
    apply b.equivFun.injective
    rw [Pi.zero_apply, LinearMap.zero_apply, map_zero]
    funext j
    let l := (b.coord j).comp (x i)
    change l v = 0
    rw [← LinearMap.trace_smulRight]
    exact vanish ((b.coord j).smulRight v)
  let cols : (∀ i, End k (c.V i)) ≃ₗ[k] c.translations :=
    LinearEquiv.piCongrRight fun i => ((finBasis k (c.V i)).constr k).symm
  refine ⟨cols.symm.trans ((LinearEquiv.ofInjective f inj).trans (.ofEq _ _ range)), ?_⟩
  intro g x y
  obtain ⟨x,rfl⟩ := cols.surjective x
  change f (cols.symm (c.translations.ρ g (cols x))) y =
    f (cols.symm (cols x)) (g⁻¹ * y)
  have step : c.translations.ρ g (cols x) = cols (R g * x) := by
    funext i j
    rfl
  rw [step, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, fm, fm,
    mul_inv_rev, inv_inv, ← mul_assoc]
  have : R (y⁻¹ * g) = R y⁻¹ * R g := funext fun _ => map_mul _ _ _
  rw [this]

end OAI.NumberTheory.Langlands.WeightMonodromy.Chorus
