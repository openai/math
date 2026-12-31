module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Arena
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.Separable
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.KernelEnergy

/-!
# Constructing the transfer device

The charge controlling our kernels consists of the squared norms of
the input anchor vectors `u i`, supplemented with squared norms of
vectors `2^n • (u i - a • u i)` for suitably chosen soft operators
`a = a(i, n)`. This ensures all anchors remain approximable by images
of soft operators in every Hilbert model.
-/

open scoped ENNReal
open MeasureTheory Submodule

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {P : Source G} {ι : Type}

private def Spans (D : Arena P ι) : Prop :=
  span ℂ {v : D.V | ∃ a i, D.act a (D.mark i) = v} = ⊤

section Transfer

variable [BorelSpace G] [SecondCountableTopology G]

/-- Charge data. We just require that for each mark, it and
arbitrarily rescaled errors are among the generators. -/
private structure Charge (D : Arena P ι) where
  J : Type
  gen : J → D.V
  B : ℝ
  spans : Spans D
  marks i : ∃ j, gen j = D.mark i
  approx i (ε : ℝ) : 0 < ε → ∃ j, ∃ z : ℂ, ‖z‖ < ε ∧
    ∃ a : P.A, P.Soft a ∧ D.mark i - D.act a (D.mark i) = z • gen j
  cap : Real.sqrt B ≤ D.cap
  bound t : ∑ j ∈ t, ‖D.embed (gen j)‖ ^ 2 ≤ B

namespace Charge

variable {D : Arena P ι} (c : Charge D)

private def setup : KernelSetup P.A D.V c.J where
  act := D.act
  gen := c.gen
  spans := by
    refine top_unique ?_
    rw [← c.spans]
    refine span_mono ?_
    rintro _ ⟨a, i, rfl⟩
    obtain ⟨j, hj⟩ := c.marks i
    exact ⟨a, j, congrArg _ hj⟩

private def orig : c.setup.Model where
  H := P.π
  rep := P.concrete
  contract a := (P.concrete_norm a).le
  asVec := D.embed
  rep_asVec a v := (D.embed_act a v).symm

variable (M : c.setup.Model)

private lemma mark_part (hk : M.kernel ∈ c.setup.kernels c.B) (i : ι) :
    M.asVec (D.mark i) ∈ M.part := by
  refine M.part_closed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨j, z, hz, a, ha, e⟩ := c.approx i (ε / (Real.sqrt c.B + 1)) (by positivity)
  refine ⟨_, M.mem_part ha (M.asVec (D.mark i)), ?_⟩
  rw [dist_eq_norm, M.rep_asVec, ← map_sub]
  change ‖M.asVec (D.mark i - D.act a (D.mark i))‖ < _
  rw [e, map_smul, norm_smul]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      ((c.setup.gen_bound _ M hk j).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
    ((lt_div_iff₀ (by positivity)).mp hz)

variable [IsTopologicalGroup G]

private lemma full (hk : M.kernel ∈ c.setup.kernels c.B) (hd : DenseRange M.asVec) :
    M.part = ⊤ := by
  have le : ⊤ ≤ M.part.comap M.asVec := by
    rw [← c.spans]
    refine span_le.mpr ?_
    rintro _ ⟨a, i, rfl⟩
    change M.asVec (c.setup.act a (D.mark i)) ∈ M.part
    rw [← M.rep_asVec]
    exact M.part_stable a _ (c.mark_part M hk i)
  exact top_unique (fun x _ => hd.induction_on x M.part_closed (fun _ => le mem_top))

private abbrev play (hk : M.kernel ∈ c.setup.kernels c.B) (hd : DenseRange M.asVec) :
    D.Play (M.asSource (c.full M hk hd)) where
  rep := M.rep
  contract := M.contract
  orbit _ := rfl
  mean := M.rep_mean _
  vec := M.asVec
  vec_act a v := (M.rep_asVec a v).symm
  bound i := by
    obtain ⟨j, hj⟩ := c.marks i
    rw [← hj]
    exact (c.setup.gen_bound _ M hk j).trans c.cap

private lemma wave {X : Type} [TopologicalSpace X] {f : ℝ → X → D.V} (h : D.Good f) :
    c.setup.Wave c.B f where
  cont_cyclic N hk hd := h.cont (c.play N hk hd)
  bound_cyclic T hT := by
    obtain ⟨C, hC⟩ := h.bound T hT
    exact ⟨C, fun N hk hd => hC (c.play N hk hd)⟩

include c in
private lemma transfer : D.Transfer := by
  have := KernelSetup.secondCountable c.orig D.injective c.bound (fun M => c.full M)
  intro X _ _ _ _ μ _ f g hf hg hlim test
  refine (c.wave hf).transfer μ (fun n => c.wave (hg n)) volume
    (fun N hd hk => hlim (c.play N hk hd)) ?_ c.orig (c.orig.isKernel c.bound)
  intro N hd he
  rcases subsingleton_or_nontrivial N.H with h | h
  · have sq (x : N.H) : ‖x‖ₑ ^ 2 = 0 := by rw [Subsingleton.elim x 0]; simp
    simp only [sq, lintegral_zero]
    exact zero_le
  · exact test (N.irred (c.full N he.1 hd) hd he) (c.play N he.1 hd)

end Charge

end Transfer

private lemma arena_exist (u : ι → P.π) (C : ℝ) (hu : ∀ i, ‖u i‖ ≤ C) :
    ∃ D : Arena P ι, (∀ i, D.embed (D.mark i) = u i) ∧ Spans D ∧ D.cap = C := by
  let S := {v : P.π | ∃ a i, P.concrete a (u i) = v}
  let V := span ℂ S
  have stable (a : P.A) : V ≤ V.comap (P.concrete a).toLinearMap := by
    refine span_le.mpr ?_
    rintro _ ⟨b, i, rfl⟩
    exact subset_span (show P.concrete a (P.concrete b (u i)) ∈ S from
      ⟨a*b, i, by rw [map_mul]; rfl⟩)
  let T : P.A →ₐ[ℂ] Module.End ℂ V := {
    toFun := fun a => (P.concrete a).toLinearMap.restrict (fun _ hx => stable a hx)
    map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
    map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp [Module.End.mul_apply])
    map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
    map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp)
    commutes' := fun r => LinearMap.ext fun x => Subtype.ext (by
      simp [Algebra.algebraMap_eq_smul_one])
  }
  let m (i : ι) : V := ⟨u i, subset_span ⟨1, i, by rw [map_one]; rfl⟩⟩
  let D : Arena P ι := {
    V := V
    act := T
    mark := m
    cap := C
    embed := V.subtype
    injective := subtype_injective V
    embed_act := fun _ _ => rfl
    embed_bound := hu }
  refine ⟨D, fun _ => rfl, ?_, rfl⟩
  change span ℂ {v | ∃ a i, T a (m i) = v} = ⊤
  apply map_injective_of_injective (subtype_injective V)
  rw [map_subtype_top, map_span]
  apply congrArg (span ℂ)
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨a, i, rfl⟩, rfl⟩
    exact ⟨a, i, rfl⟩
  · rintro _ ⟨a, i, rfl⟩
    exact ⟨_, ⟨a, i, rfl⟩, rfl⟩

variable [BorelSpace G] [SecondCountableTopology G]

private lemma supplement (hs : P.HasSoftApprox) (D : Arena P ι)
    (v : D.V) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : D.V,
      (δ = 1 → w = v) ∧
      (∃ a, P.Soft a ∧ v - D.act a v = (δ : ℂ) • w) ∧
      ‖D.embed w‖ ^ 2 ≤ ‖D.embed v‖ ^ 2 * δ := by
  have ht : P.Soft 0 := by
    simp only [Soft, mul_zero]
    exact continuous_const
  by_cases h : δ = 1
  · subst δ
    exact ⟨v, fun _ => rfl, ⟨0, ht, by simp⟩, by simp⟩
  by_cases hv : v = 0
  · subst v
    exact ⟨0, fun _ => rfl, ⟨0, ht, by simp⟩, by simp⟩
  have hp : 0 < ‖D.embed v‖ := norm_pos_iff.mpr (by
    rw [← map_zero D.embed]
    exact D.injective.ne hv)
  have h' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  obtain ⟨a, ha, le⟩ := hs (D.embed v) (δ * (‖D.embed v‖ * Real.sqrt δ)) (by positivity)
  let w := (δ : ℂ)⁻¹ • (v - D.act a v)
  have e : (δ : ℂ) • w = v - D.act a v := smul_inv_smul₀ h' _
  refine ⟨w, fun he => (h he).elim, ⟨a, ha, e.symm⟩, ?_⟩
  rw [norm_sub_rev, ← D.embed_act, ← map_sub, ← e, map_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at le
  exact (pow_le_pow_left₀ (norm_nonneg _) ((mul_lt_mul_iff_right₀ hδ).mp le).le 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hδ.le])

/-- Existence of an arena for square summable families. -/
public theorem HasSoftApprox.hasTransfer [IsTopologicalGroup G] (hs : P.HasSoftApprox) :
    P.HasTransfer := by
  intro ι u hu
  let δ := fun n : ℕ => (1/2 : ℝ)^n
  have hδ n : 0 < δ n := by unfold δ; positivity
  let f : ι × ℕ → ℝ := fun x => ‖u x.1‖ ^ 2 * δ x.2
  have hf (x) : 0 ≤ f x := mul_nonneg (sq_nonneg _) (hδ _).le
  have sm : Summable f :=
    hu.mul_of_nonneg summable_geometric_two (fun _ => sq_nonneg _) (fun _ => (hδ _).le)
  let B := ∑' x, f x
  obtain ⟨D, he, hd, hc⟩ := arena_exist u (Real.sqrt B) (fun i =>
    Real.le_sqrt_of_sq_le (by
      simpa only [f, δ, pow_zero, mul_one] using sm.le_tsum (i, 0) (fun _ _ => hf _)))
  choose w hw using fun (x : ι × ℕ) =>
    supplement hs D (D.mark x.1) (δ x.2) (hδ x.2)
  refine ⟨D, he, Charge.transfer {
    J := ι × ℕ
    gen := w
    B := B
    spans := hd
    marks := fun i => ⟨(i, 0), (hw _).1 (pow_zero _)⟩
    approx := ?_
    cap := hc.ge
    bound := ?_
  }⟩
  · intro i ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
    refine ⟨(i, n), (δ n : ℂ), ?_, (hw (i, n)).2.1⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (hδ n).le]
    exact hn
  · intro t
    refine le_trans (Finset.sum_le_sum ?_) (sm.sum_le_tsum t (fun _ _ => hf _))
    intro x _
    simpa only [he] using (hw x).2.2

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source
