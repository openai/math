module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Rank
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Mag
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Global
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.QMarks
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.IntegerHeight

/-! # Integral boxes from adelic boxes

Proof of the integral box theorem assuming the adelic box
theorem and the equivalence of the integer and projective forms
of the joint property over ℚ. The comparison also works for
tightened or relaxed bounds: negative relaxation of the adelic
system forces integrality, and positive relaxation of that system
admits the integral points of the similarly relaxed box.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Filter Arith Function

/-! ## Transport to an isometrically isomorphic completion -/

namespace Tests
variable {K L L' V : Type} [Field K] [NormedField L] [NormedField L'] [Algebra K L] [Algebra K L']
  [AddCommGroup V] [Module K V]

/-- Change of local field. We give e pointing from new to old. -/
@[implicit_reducible]
def transport (A : Tests K L V) (e : L' ≃ₐ[K] L) : Tests K L' V where
  ι := A.ι
  row j := e.symm.toLinearEquiv.toLinearMap.comp (A.row j)
  wt := A.wt

lemma DefinedOver.transport {E : IntermediateField K L} {A : Tests K L V}
    (h : A.DefinedOver E) (e : L' ≃ₐ[K] L) :
    (A.transport e).DefinedOver (E.comap e.toAlgHom) := by
  intro j x
  change e (e.symm (A.row j x)) ∈ E
  rw [e.apply_symm_apply]
  exact h j x


lemma mag_transport (A : Tests K L V) (e : L' ≃ₐ[K] L) (he : ∀ x, ‖e x‖ = ‖x‖)
    (t : ℝ) (x : V) :
    (A.transport e).mag t x = A.mag t x := by
  rw [mag_iSup, mag_iSup]
  refine iSup_congr fun j => ?_
  change Real.exp (A.wt j * t) * ‖e.symm (A.row j x)‖ = _
  rw [← he, e.apply_symm_apply]

variable [FiniteDimensional K V]

lemma IsBasis.transport {A : Tests K L V} {J : Type} [Fintype J] {r : J → A.ι}
    (h : A.IsBasis r) (e : L' ≃ₐ[K] L) :
    (A.transport e).IsBasis r := by
  apply isBasis_of_li h.card
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have he : ∑ j, e (c j) • (A.row ∘ r) j = 0 := by
    ext x
    have hx := congrArg e (DFunLike.congr_fun hc x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      map_zero, map_sum, map_mul] at hx ⊢
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hx
    exact congrArg (_ * ·) (e.apply_symm_apply _).symm
  exact (map_eq_zero e).mp ((Fintype.linearIndependent_iff.mp h.2) _ he i)

lemma Spans.transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    (A.transport e).Spans := by
  obtain ⟨r,hr⟩ := h.exists_isBasis
  exact (hr.transport e).spans

private lemma le_transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    A.cost ≤ (A.transport e).cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  exact hr.sum_eq.ge.trans (hr.isBasis.transport e).le_cost

lemma Spans.cost_transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    (A.transport e).cost = A.cost := by
  have he : (A.transport e).transport e.symm = A := by
    cases A
    unfold Tests.transport
    congr 1
    ext
    exact e.apply_symm_apply _
  exact le_antisymm (by simpa only [he] using le_transport (h.transport e) e.symm)
    (le_transport h e)

end Tests

/-! ## Adelic data attached to an integral box -/

namespace BoxData

attribute [local instance 2000] Place.instAlgebraCompletion

variable {S : Finset Nat.Primes} {d : Type} [Fintype d] (B : BoxData S d)

def adelic : TestSystem (qMarks S) d where
  test := qMarks.elim
    ((B.real.append (Tests.coords ℚ ℝ d)).transport (qMarks.archEquiv S))
    (fun p => ((B.padic p).append (Tests.coords ℚ _ d)).transport (qMarks.finEquiv p))
  spans := qMarks.elim
    (by rw [qMarks.elim_arch]; exact ((Tests.coords_spans ..).append_left _).transport _)
    (fun p => by rw [qMarks.elim_fin]; exact ((Tests.coords_spans ..).append_left _).transport _)

lemma adelic_arch :
    B.adelic.test (qMarks.arch S) =
      (B.real.append (Tests.coords ℚ ℝ d)).transport (qMarks.archEquiv S) := by
  simp only [adelic, qMarks.elim_arch]

lemma adelic_fin (p : S) :
    B.adelic.test (qMarks.fin p) =
      ((B.padic p).append (Tests.coords ℚ _ d)).transport (qMarks.finEquiv p) := by
  simp only [adelic, qMarks.elim_fin]

lemma cost_adelic : B.adelic.cost = B.cost := by
  funext U
  unfold TestSystem.cost cost
  simp only [Place.rat_weight, one_mul]
  rw [qMarks.sum, adelic_arch]
  congr 1
  · exact (((Tests.coords_spans ..).append_left _).restrict _).cost_transport _
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [adelic_fin]
    exact (((Tests.coords_spans ..).append_left _).restrict _).cost_transport _

lemma DefinedOver.adelic {B : BoxData S d} {E D} (h : B.DefinedOver E D) :
    B.adelic.DefinedOver (qMarks.coeff E D) := by
  refine qMarks.elim ?_ (fun p => ?_)
  · rw [adelic_arch, qMarks.coeff_arch]
    exact (h.1.append (Tests.coords_definedOver _ _ _ _)).transport _
  · rw [adelic_fin, qMarks.coeff_fin]
    exact ((h.2 p).append (Tests.coords_definedOver _ _ _ _)).transport _

private lemma chart_mag {L : Type} [NormedField L] [CharZero L]
    (v : Place ℚ) (T : Tests ℚ L (d → ℚ))
    (e : v.Completion ≃ₐ[ℚ] L) (he : ∀ x, ‖e x‖ = ‖x‖)
    (t : ℝ) (x : d → ℚ) :
    ((T.append (Tests.coords ℚ L d)).transport e).mag t x =
      max (T.mag t x) (supNormAt v x) := by
  rw [Tests.mag_transport _ _ he, Tests.mag_append, Tests.mag_coords]
  congr 1
  refine iSup_congr fun i => ?_
  rw [← e.commutes, he, Place.norm_algebraMap]

lemma mag_arch (t : ℝ) (x : d → ℚ) :
    B.adelic.mag t (qMarks.arch S).val x =
      max (B.real.mag t x) (supNormAt (qMarks.arch S).val x) := by
  rw [TestSystem.mag, dite_eq_left (qMarks.arch S).prop]
  rw [adelic_arch]
  exact chart_mag _ _ _ qMarks.norm_archEquiv _ _

lemma mag_fin (t : ℝ) (p : S) (x : d → ℚ) :
    B.adelic.mag t (qMarks.fin p).val x =
      max ((B.padic p).mag t x) (supNormAt (qMarks.fin p).val x) := by
  rw [TestSystem.mag, dite_eq_left (qMarks.fin p).prop]
  rw [adelic_fin]
  exact chart_mag _ _ _ (qMarks.norm_finEquiv p) _ _

lemma sup_le_mag (t : ℝ) (v : Place ℚ) (x : d → ℚ) :
    supNormAt v x ≤ B.adelic.mag t v x := by
  by_cases hv : v ∈ qMarks S
  · suffices ∀ w : qMarks S, supNormAt w.val x ≤ B.adelic.mag t w.val x from this ⟨_,hv⟩
    exact qMarks.elim (by rw [mag_arch]; exact le_max_right ..)
      (fun p => by rw [mag_fin]; exact le_max_right ..)
  · rw [TestSystem.mag, dite_eq_right hv]

lemma mag_arch_cast (t : ℝ) (x : d → ℤ) :
    B.adelic.mag t (qMarks.arch S).val (cast x) =
      max (B.real.mag t (cast x)) ‖x‖ := by
  rw [mag_arch]
  exact congrArg _ (supNormAt_inf_intCast _ x)

variable {s e H : ℝ}

lemma mem_box_mag (hH : 0 < H) (x : d → ℤ) :
    x ∈ B.box H s e ↔
      B.adelic.mag (Real.log H) (qMarks.arch S).val (cast x) ≤ H ^ (s + e) ∧
      ∀ p, (B.padic p).mag (Real.log H) (cast x) ≤ H ^ e := by
  rw [mag_arch_cast, max_le_iff, and_comm (a := B.real.mag _ _ ≤ _), and_assoc]
  simp only [box, Set.mem_ofPred, Tests.mag_le_rpow hH, add_sub_right_comm s,
    show ∀ w : ℝ, e - w = -w + e from fun _ => by ring]

lemma box_le_adelic (hH : 1 ≤ H) (he : 0 ≤ e) :
    cast '' B.box H s e ⊆ B.adelic.box H s e := by
  classical
  rintro _ ⟨x,hx,rfl⟩ v
  rw [mem_box_mag _ (zero_lt_one.trans_le hH)] at hx
  by_cases hv : v ∈ qMarks S
  · rw [ite_eq_left hv]
    suffices ∀ w : qMarks S,
        B.adelic.mag (Real.log H) w.val (cast x) ≤ if w.val.IsInf then H ^ (s+e) else H ^ e
      from this ⟨_,hv⟩
    refine qMarks.elim ?_ (fun p => ?_)
    · rw [ite_eq_left (show (qMarks.arch S).val.IsInf from rfl)]
      exact hx.1
    · have hn : ¬(qMarks.fin p).val.IsInf := Place.not_isInf_fin _
      rw [ite_eq_right hn, mag_fin]
      exact max_le (hx.2 p) ((supNormAt_intCast_le_one _ hn _).trans (Real.one_le_rpow hH he))
  · have hn := mt ((qMarks S).mem_of_isInf (v := v)) hv
    rw [ite_eq_right hn, ite_eq_right hv, TestSystem.mag, dite_eq_right hv]
    exact supNormAt_intCast_le_one _ hn _

lemma adelic_le_box (hH : 1 ≤ H) (he : e ≤ 0) :
    B.adelic.box H s e ⊆ cast '' B.box H s e := by
  intro x hx
  have hi (i : d) : IsIntegral ℤ (x i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    apply (le_supNormAt (.fin v) x i).trans
    refine le_trans ((B.sup_le_mag ..).trans (hx (.fin v))) ?_
    rw [ite_eq_right (Place.not_isInf_fin _)]
    split
    · exact Real.rpow_le_one_of_one_le_of_nonpos hH he
    · exact le_rfl
  choose z hz using fun i => IsIntegrallyClosed.isIntegral_iff.mp (hi i)
  have hzx : cast z = x := funext fun i => by simpa [cast] using hz i
  refine ⟨z, ?_, hzx⟩
  rw [mem_box_mag _ (zero_lt_one.trans_le hH), hzx]
  constructor
  · have hm := hx (qMarks.arch S).val
    rwa [ite_eq_left (show (qMarks.arch S).val.IsInf from rfl)] at hm
  · intro p
    have hn : ¬(qMarks.fin p).val.IsInf := Place.not_isInf_fin _
    have hm := hx (qMarks.fin p).val
    rw [ite_eq_right hn, ite_eq_left (qMarks.fin p).prop, mag_fin] at hm
    exact (le_max_left ..).trans hm

/-! ## Transfer the conclusions -/

variable {γ : ℕ → ℝ}

lemma face_of_adelic {W} (h : B.adelic.FaceConclusions γ s W) :
    HasBoxFace cast B.box 1 B.cost γ s W := by
  have hf : HasBoxFace id B.adelic.box 1 B.cost γ s W := by
    simpa [cost_adelic] using h.boxFace
  refine ⟨hf.toHasFace, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ,hδ,hc⟩ := hf.count ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hc,eventually_ge_atTop 1] with H hcH hH T hsub hsup
    obtain ⟨hfin,hbound⟩ := hcH (cast '' T)
      ((B.adelic_le_box hH (neg_nonpos.mpr hδ.le)).trans (Set.image_mono hsub))
      ((Set.image_mono hsup).trans (B.box_le_adelic hH hδ.le))
    rw [Set.ncard_image_of_injective _ cast_injective] at hbound
    exact ⟨hfin.of_finite_image cast_injective.injOn, hbound⟩
  · obtain ⟨δ,hδ,hu⟩ := hf.upper
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hu,eventually_ge_atTop 1] with H huH hH
    rw [Set.image_id] at huH
    exact (Submodule.span_mono (B.box_le_adelic hH hδ.le)).trans huH
  · intro r hr
    obtain ⟨δ,hδ,hl⟩ := hf.lower r hr
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hl,eventually_ge_atTop 1] with H hlH hH
    rw [Set.image_id] at hlH
    exact hlH.trans (Submodule.span_mono (B.adelic_le_box hH (neg_nonpos.mpr hδ.le)))

lemma minima_of_adelic (h : HasBoxMinima id B.adelic.box γ) :
    HasBoxMinima cast B.box γ where
  past i hi ε hε := by
    obtain ⟨δ,hδ,hp⟩ := h.past i hi ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hp,eventually_ge_atTop 1] with H hpH hH
    rw [Set.image_id, Set.image_id] at hpH
    exact ⟨hpH.1.trans_le (Submodule.finrank_mono (Submodule.span_mono
        (B.adelic_le_box hH (neg_nonpos.mpr hδ.le)))),
      (Submodule.finrank_mono (Submodule.span_mono (B.box_le_adelic hH hδ.le))).trans hpH.2⟩

lemma conclusions_of_adelic (hp : B.adelic.PolygonConclusions γ)
    (hf : ∀ s, ∃ W, B.adelic.FaceConclusions γ s W)
    (hm : HasBoxMinima id B.adelic.box γ) :
    B.Conclusions := by
  have hp' := hp.toIsLowerPolygon
  rw [cost_adelic] at hp'
  constructor
  · exact ⟨γ, hp', (fun s => (hf s).imp fun _ => B.face_of_adelic), B.minima_of_adelic hm⟩
  · intro s hs
    obtain ⟨W,hW⟩ := hf s
    have h := B.face_of_adelic hW
    have he : W = ⊥ := by
      by_contra hne
      have hn : 0 ≤ score B.cost s W := by
        simpa [score, cost_bot] using h.le ⊥
      exact (hs W hne).not_ge (sub_nonneg.mp hn)
    subst W
    obtain ⟨δ,hδ,hu⟩ := h.upper
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hu,eventually_ge_atTop 0] with H huH hH
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (B.zero_mem hH _ _))
    intro x hx
    have hz : cast x = 0 :=
      (Submodule.mem_bot _).mp (huH (Submodule.subset_span ⟨x,hx,rfl⟩))
    exact Set.mem_singleton_iff.mpr (cast_injective (hz.trans cast_zero.symm))

end BoxData

theorem IntegralBoxTheorem.assemblyStep :
    AdelicBoxTheorem → IntegerEquivalence → IntegralBoxTheorem := by
  intro had hie S E D iq d _ B hB
  obtain ⟨_,_,hp,hf,hm⟩ := had ((hie S E D).mp iq) B.adelic hB.adelic
  exact B.conclusions_of_adelic hp hf hm

end OAI.NumberTheory.Transcendence.CurvePeriods
