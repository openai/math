module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Anchor

/-!
# Linear interpolation in partner model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

namespace Anchor

variable {A Z : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [One Z]
variable {q : Z → A} {d : ℕ} [NeZero d] {D : Data A}

open scoped RealInnerProductSpace

variable (c : Anchor q d D)

include c in
/-- Stamp cross terms are quadratic in probes, vanishing if one of the
two probes is zero. -/
private theorem quad_cross (i j : Pair d) :
    ∃ Q : D.W (Pair d) → QuadraticForm ℝ (Pair d → A),
      ∀ p, Test q p → ∀ᵐ w ∂(D.law _),
        (∀ v : Pair d → V d, stamp v = D.receipt p w → ⟪v i, v j⟫ = Q w p) ∧
        (p i = 0 ∨ p j = 0 → Q w p = 0) := by
  choose F hF using (c.laws.fees (Pair d)).quadratic
  let Q w := (2 : ℝ)⁻¹ • (F (unit i + unit j) w - F (unit i) w - F (unit j) w)
  refine ⟨Q, fun p hp => ?_⟩
  have hvan : ∀ᵐ w ∂(D.law _), ∀ k, p k = 0 → D.receipt p w (unit k) = 0 := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ?_
    exact (c.laws.fees _).vanishes p hp k hk
  filter_upwards [hvan, ae_all_iff.mpr (fun x => hF x p hp), c.laws.exists_cloud hp]
    with w hw hf ⟨v, hv⟩
  have h (x : Pair d → V d) (hx : stamp x = D.receipt p w) : ⟪x i, x j⟫ = Q w p := by
    have e := cross_stamp x i j
    simp only [hx, Data.receipt, hf] at e
    simp only [Q, smul_apply, sub_apply, e, smul_eq_mul]
    ring
  refine ⟨h, ?_⟩
  have hw (k) (hk : p k = 0) : v k = 0 := by simpa [← hv, stamp] using hw k hk
  rintro (hi|hj)
  · rw [← h v hv, hw i hi, inner_zero_left]
  · rw [← h v hv, hw j hj, inner_zero_right]

/-- Pair cross terms linear in admissible first probe (partner fixed). -/
private theorem linear_cross (i j : Fin d) :
    ∃ L : D.W (Pair d) → A →ₗ[ℝ] ℝ,
      ∀ a, Ad q a → ∀ᵐ w ∂(D.law _), ∀ x, c.Model w a x →
        ⟪x i, c.center (D.pull .inr w) j⟫ = L w a := by
  obtain ⟨Q, hQ⟩ := c.quad_cross (.inl i) (.inr j)
  let b : Pair d → A := joint 0 (q 1)
  let T : A →ₗ[ℝ] (Pair d → A) :=
    { toFun := fun a => joint a 0
      map_add' := by intros; funext k; cases k <;> simp [joint]
      map_smul' := by intros; funext k; cases k <;> simp [joint] }
  refine ⟨fun w => ((Q w).polarBilin b).comp T, fun a ha => ?_⟩
  have hb : Test q b := (Test.zero _ _).elim (Test.const _ _ _)
  have ht : Test q (T a) := Test.elim (fun _ => ha) (Test.zero _ _)
  filter_upwards [hQ _ (test ha), hQ _ hb, hQ _ ht] with w hw h0 h1
  intro x hx
  have eq : ⟪x i, c.center (D.pull .inr w) j⟫ = Q w (joint a (q 1)) :=
    hw.1 (Sum.elim _ _) hx
  have e : joint a (q 1) = b + T a := by
    funext k; cases k <;> simp [b, T, joint]
  rw [eq, e, QuadraticMap.map_add (Q w), h0.2 (.inl rfl), h1.2 (.inr rfl), zero_add, zero_add]
  rfl

omit [One Z] in
private theorem expansion [FiniteDimensional ℝ A] (q : Z → A) :
    ∃ (I : Type) (_ : Fintype I) (z : I → Z) (C : I → A →L[ℝ] ℝ),
      ∀ a, Ad q a → (∑ i, C i a • q (z i)) = a := by
  obtain ⟨S, hs, he, hi⟩ := exists_linearIndependent ℝ (range q)
  let := hi.finite
  let := Fintype.ofFinite S
  choose z hz using fun i : S => hs i.property
  let T := Submodule.span ℝ (range (Subtype.val : S → A))
  let b : Module.Basis S ℝ T := Module.Basis.span hi
  obtain ⟨P, hp⟩ := (LinearMap.id : T →ₗ[ℝ] T).exists_extend
  refine ⟨S, inferInstance, z, fun i => ((b.coord i).comp P).toContinuousLinearMap, fun a ha => ?_⟩
  have hm : a ∈ T := by
    obtain ⟨r,u,rfl⟩ := ha
    have : q u ∈ T := by
      have h : q u ∈ Submodule.span ℝ (range q) :=
        Submodule.subset_span (mem_range_self _)
      simpa [T, he] using h
    exact T.smul_mem r this
  have heq : P a = ⟨a, hm⟩ := DFunLike.congr_fun hp ⟨a, hm⟩
  have e := congrArg T.subtype ((b.sum_repr (P a)).trans heq)
  have eb (i : S) : T.subtype (b i) = i.val := congrArg T.subtype (Module.Basis.span_apply hi i)
  simp only [map_sum, map_smul, eb] at e
  simp only [hz]
  exact e

def eval (a : A) (y : BasisLabel d A) : Block d :=
  fun i => y i a

/-- Measured pair model identity for each admissible joint probe,
conditional on good bases in both blocks. -/
def Fits (Y : D.W (Pair d) → BasisLabel d A) : Prop :=
  ∀ a, Ad q a → ∀ᵐ w ∂(D.law _), w ∈ c.ok → c.Model w a (eval a (Y w))

theorem interpolate [FiniteDimensional ℝ A] (sel : Selector) :
    ∃ Y, Thin Y ∧ c.Fits Y := by
  obtain ⟨S, _, z, C, hexp⟩ := expansion q
  choose X ht hx using fun s => c.sample sel (z s)
  let T (b : S → Block d) : BasisLabel d A :=
    fun i => ∑ s, ContinuousLinearMap.smulRightL ℝ A _ (C s) (b s i)
  have hT : Continuous T := by unfold T; fun_prop
  let Y := fun w => T (fun s => X s w)
  refine ⟨Y, (Thin.pi ht).map hT, fun a ha => ?_⟩
  choose L hL using c.linear_cross
  have hl (u) (hu : Ad q u) :
      ∀ᵐ w ∂(D.law _), ∀ i j x, c.Model w u x →
        ⟪x i, c.center (D.pull .inr w) j⟫ = L i j w u :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hL i j u hu
  filter_upwards [c.model_exists ha, hl a ha, ae_all_iff.mpr hx,
    ae_all_iff.mpr (fun s => hl _ (ad q (z s)))] with w hw hlw hxw hlz
  intro ho
  obtain ⟨x, xm⟩ := hw ho
  suffices eval a (Y w) = x by rwa [this]
  funext i
  refine block_ext (c.center_basis (D.pull .inr w)) fun j => ?_
  have e := congrArg (L i j w) (hexp a ha)
  rw [hlw i j x xm, ← e, map_sum]
  simp only [eval, Y, T, sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun s _ => ?_
  change ⟪C s a • X s w i, _⟫ = _
  rw [real_inner_smul_left, hlz s i j _ (hxw s ho), map_smul, smul_eq_mul]

/-! Tighten label range to bases valid at all phases simultaneously. -/

private theorem joint_mem {W E I : Type} [MeasurableSpace W]
    [TopologicalSpace E] [SecondCountableTopology E]
    {μ : Measure W} {S : Set W} {f : W → E} {B : I → Set E}
    (hc : ∀ i, IsClosed (B i))
    (h : ∀ i, ∀ᵐ w ∂μ, w ∈ S → f w ∈ B i) :
    ∀ᵐ w ∂μ, w ∈ S → f w ∈ ⋂ i, B i := by
  obtain ⟨T, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable _
    (fun i => (hc i).isOpen_compl)
  filter_upwards [(ae_ball_iff ht).mpr (fun i _ => h i)] with w hw
  intro hS
  have e := congrArg (·ᶜ) he
  simp only [compl_iUnion, compl_compl] at e
  rw [← e]
  exact mem_iInter₂.mpr fun i hi => hw i hi hS

theorem fit_exists [FiniteDimensional ℝ A] (sel : Selector) :
    ∃ Y K, c.Fits Y ∧ Measurable Y ∧ IsCompact K ∧ (∀ w, Y w ∈ K) ∧
      (∀ y ∈ K, ∀ z, LinearIndependent ℝ (eval (q z) y)) ∧
      (∀ y ∈ K, ∀ z x, ‖combo y (q z) x‖ = ‖combo y (q 1) x‖) := by
  classical
  obtain ⟨Y, ⟨hm, K₀, hc, hr⟩, h⟩ := c.interpolate sel
  let t (z : Z) (y : BasisLabel d A) := stamp (eval (q z) y)
  let B (z : Z) := {y | t z y ∈ stamp '' c.box ∧ t z y = t 1 y}
  have ct (z : Z) : Continuous (t z) :=
    continuous_stamp.comp (by unfold eval; fun_prop)
  have cb (z : Z) : IsClosed (B z) :=
    (c.compact_image.isClosed.preimage (ct z)).inter (isClosed_eq (ct _) (ct _))
  let K := K₀ ∩ ⋂ z, B z
  have ck : IsCompact K := hc.inter_right (isClosed_iInter cb)
  have ht (z : Z) : ∀ᵐ w ∂(D.law _), w ∈ c.ok →
      t z (Y w) = stamp (c.center (D.pull .inl w)) := by
    filter_upwards [h _ (ad q z), c.model_common z] with _ hw he
    exact fun ho => he ho _ (hw ho)
  have hb (z : Z) : ∀ᵐ w ∂(D.law _), w ∈ c.ok → Y w ∈ B z := by
    filter_upwards [ht z, ht 1] with _ hz h1
    intro ho
    exact ⟨⟨_, c.mem _, (hz ho).symm⟩, (hz ho).trans (h1 ho).symm⟩
  have hk : ∀ᵐ w ∂(D.law _), w ∈ c.ok → Y w ∈ K :=
    (joint_mem cb hb).mono fun w hw ho => ⟨hr w, hw ho⟩
  have hf : ∃ᶠ w in ae (D.law _), w ∈ c.ok :=
    frequently_ae_iff.mpr c.pos_ok.ne'
  obtain ⟨u, uo, hu⟩ := (hf.and_eventually hk).exists
  let Y' (w) := if Y w ∈ K then Y w else Y u
  refine ⟨Y', K, ?_, Measurable.ite (ck.measurableSet.preimage hm) hm measurable_const, ck,
    ?_, ?_, ?_⟩
  · intro a ha
    filter_upwards [hk, h a ha] with w hw he
    intro ho
    simpa only [Y', ite_eq_left (hw ho)] using he ho
  · intro w
    unfold Y'
    split
    · assumption
    · exact hu uo
  · intro y hy z
    exact c.cert_basis (mem_iInter.mp hy.2 z).1
  · intro y hy z x
    have e : ‖combo y (q z) x‖ ^ 2 = ‖combo y (q 1) x‖ ^ 2 :=
      congrFun (mem_iInter.mp hy.2 z).2 x
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

end Anchor

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
