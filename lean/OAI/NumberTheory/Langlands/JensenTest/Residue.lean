module

public import OAI.NumberTheory.Langlands.JensenTest.AC
public import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Residue patching

Each integral analytic function has the same residue as its central
value, almost everywhere. Indeed, any ball strictly smaller than unit
and separating these residues has measure zero by Jensen. Tightness
suffices to globalize; no countable additivity needed.

Thus we may pass to a larger algebra allowing almost-everywhere
modifications and individually patch the functions to guarantee
constant residue everywhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.JensenTest

open Set Filter Topology

variable {Ω K : Type*} [TopologicalSpace Ω] [NormedField K]

/-- Bounded continuous representatives, respecting the center and
the filter of full-mass sets. -/
def widen (J : JensenTest Ω) (R : Subalgebra K (Ω → K)) : Subalgebra K (Ω → K) where
  carrier := {f | HasBound f ∧ Continuous f ∧ ∃ g ∈ R,
    f J.center = g J.center ∧ f =ᶠ[J.source.ae] g}
  mul_mem' := by
    rintro _ _ ⟨a,b,g,c,d,e⟩ ⟨a',b',g',c',d',e'⟩
    exact ⟨a.mul a', b.mul b', _, R.mul_mem c c', congrArg₂ _ d d', e.mul e'⟩
  add_mem' := by
    rintro _ _ ⟨a,b,g,c,d,e⟩ ⟨a',b',g',c',d',e'⟩
    exact ⟨a.add a', b.add b', _, R.add_mem c c', congrArg₂ _ d d', e.add e'⟩
  algebraMap_mem' c :=
    ⟨.const c, continuous_const, _, R.algebraMap_mem c, rfl, .rfl⟩

namespace AC

variable {J : JensenTest Ω} {R : Subalgebra K (Ω → K)} {f : Ω → K}

lemma log_mean_ae (ac : J.AC R) (hf : f ∈ R) {d : Ω → ℝ} (hd : HasBound d)
    (h : ∀ᶠ x in J.source.ae, ‖f x‖ ≤ Real.exp (d x)) :
    ‖f J.center‖ ≤ Real.exp (J.source d) := by
  obtain ⟨C,hC⟩ := (ac.bounded hf).norm_le
  let e x := if ‖f x‖ ≤ Real.exp (d x) then d x else C
  have he : HasBound e := hd.ite (.const _)
  have eq : e =ᶠ[J.source.ae] d := h.mono fun _ hx => ite_eq_left hx
  rw [← J.source.congr_ae he hd eq]
  refine ac.log_mean hf he (fun x => ?_)
  unfold e
  split
  · assumption
  · linarith [Real.add_one_le_exp C, hC x]

lemma widen (ac : J.AC R) : J.AC (J.widen R) where
  tight := ac.tight
  lc := ac.lc
  bounded h := h.1
  continuous h := h.2.1
  log_mean := by
    rintro f ⟨_,_,g,hg,h0,h⟩ d hd le
    rw [h0]
    apply ac.log_mean_ae hg hd
    filter_upwards [h] with x hx
    rw [← hx]
    exact le _

variable (na : IsNonarchimedean (norm : K → ℝ))
include na

lemma residue (ac : J.AC R) (hf : f ∈ R) (b : ∀ x, ‖f x‖ ≤ 1) :
    ∀ᶠ x in J.source.ae, ‖f x - f J.center‖ < 1 := by
  let D := {x | 1 ≤ ‖f x - f J.center‖}
  have small (x : Ω) (hx : x ∈ D) : ∃ U ∈ 𝓝 x, J.source.mass U ≤ 0 := by
    let U := {y | ‖f y - f x‖ < Real.exp (-1)}
    refine ⟨U, (isOpen_lt ((ac.continuous hf).sub continuous_const).norm continuous_const).mem_nhds
      (by simp [Real.exp_pos]), ?_⟩
    have mem : (fun y => f y - f x) ∈ R := R.sub_mem hf (R.algebraMap_mem _)
    have le := ac.log_mean mem ((HasBound.const (-1:ℝ)).indicator U) (by
      intro y
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy]
        exact le_of_lt hy
      · rw [indicator_of_notMem hy, Real.exp_zero,sub_eq_add_neg]
        exact (na _ _).trans (max_le (b y) (by simpa using b x)))
    rw [Mean.indicator_const, norm_sub_rev] at le
    have u : Real.exp 0 ≤ Real.exp (-1 * J.source.mass U) :=
      (Real.exp_zero).trans_le (le_trans hx le)
    simpa using Real.exp_le_exp.mp u
  rw [Mean.ae_iff]
  apply le_antisymm (J.source.mass_le_one _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C,hC,t⟩ := ac.tight ε hε
  have closed : IsClosed D :=
    isClosed_le continuous_const ((ac.continuous hf).sub continuous_const).norm
  have null : J.source.mass (C ∩ D) ≤ 0 := by
    refine (hC.inter_right closed).induction_on (p := fun s => J.source.mass s ≤ 0) (by simp)
      (fun _ _ h e => (J.source.mass_mono h).trans e)
      (fun _ _ h h' => (J.source.mass_union_le ..).trans (add_nonpos h h')) ?_
    intro x hx
    obtain ⟨U,hU,e⟩ := small x hx.2
    exact ⟨U,nhdsWithin_le_nhds hU,e⟩
  have sub : C ⊆ (C ∩ D) ∪ {x | ‖f x - f J.center‖ < 1} :=
    fun x hx => (le_or_gt 1 ‖f x - f J.center‖).imp_left fun h => ⟨hx,h⟩
  have := (J.source.mass_mono sub).trans (J.source.mass_union_le ..)
  linarith

lemma patch (ac : J.AC R) (hf : f ∈ R) (b : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g ∈ J.widen R, (∀ x, ‖g x - f J.center‖ < 1) ∧
      g J.center = f J.center ∧ g =ᶠ[J.source.ae] f := by
  let c := f J.center
  let g x := if ‖f x - c‖ < 1 then f x else c
  have e : g J.center = f J.center := by simp [g,c]
  have h : g =ᶠ[J.source.ae] f := (ac.residue na hf b).mono fun _ hx => ite_eq_left hx
  have cg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h0 : ‖f x - c‖ < 1
    · apply ((ac.continuous hf).continuousAt (x := x)).congr_of_eventuallyEq
      have n : ∀ᶠ y in 𝓝 x, ‖f y - c‖ < 1 :=
        (isOpen_lt ((ac.continuous hf).sub continuous_const).norm continuous_const).mem_nhds h0
      exact n.mono fun _ hy => ite_eq_left hy
    · refine (continuousAt_const (y := c)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.tendsto_nhds.mp ((ac.continuous hf).tendsto x) 1
        zero_lt_one] with y hy
      refine ite_eq_right (fun h1 => h0 ?_)
      rw [← sub_add_sub_cancel (f x) (f y) c]
      rw [dist_comm, dist_eq_norm] at hy
      exact (na _ _).trans_lt (max_lt hy h1)
  refine ⟨g, ⟨(ac.bounded hf).ite (.const _), cg, f, hf, e, h⟩, ?_, e, h⟩
  intro x
  unfold g
  split
  · assumption
  · simp [c]

end AC

end OAI.NumberTheory.Langlands.JensenTest
