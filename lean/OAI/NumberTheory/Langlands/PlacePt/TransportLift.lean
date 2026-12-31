module

public import OAI.NumberTheory.Langlands.PointRestrict
public import OAI.NumberTheory.Langlands.PlacePt.Transport
import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
# Lifting transports

A Galois match of the absolute values attached to points lifts to a
transport, by orbit transitivity at every finite level.
-/

public noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

lemma locallyConstant_place (ι : ClosureHom ℚ F) :
    IsLocallyConstant (fun x : PlacePt K => x.place ι) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr (isOpen_placeFiber K ι)

lemma locallyConstant_abv (r : AlgClosure ℚ) :
    IsLocallyConstant (fun x : PlacePt K => x.abv r) := by
  let E := IntermediateField.adjoin ℚ ({r} : Set (AlgClosure ℚ))
  let s : E := ⟨r, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
  have := NumberField.of_module_finite ℚ E
  let ι := ClosureHom.ofEmb (algebraMap ℚ E) E.val.toRingHom E.val.commutes
  have e : ι.emb ι.finite s = r :=
    congrArg (fun f : E →+* _ => f s) (ClosureHom.ofEmb_emb ..)
  have : (fun x : PlacePt K => x.abv r) = (fun v : Place E => v.abv s) ∘ (·.place ι) :=
    funext (fun x => (congrArg x.abv e).symm.trans (x.abv_emb ι s))
  rw [this]
  exact (locallyConstant_place ι).comp _

lemma abv_time_smul (x : PlacePt K) (t : Multiplicative ℝ) :
    ((t, (1 : K)) • x).abv = x.abv := by
  have e : TimeGroup.gal K (t, 1) = 1 := map_one (GalCompact.gal K)
  ext r
  simpa [e] using x.abv_smul (t, 1) r

variable {x y : PlacePt K}

lemma abv_transport {k : K} (hk : k ∈ transport x y) :
    (((1, k) : TimeGroup K) • x).abv = y.abv := by
  ext r
  have hc : Continuous (fun k : K => (((1, k) : TimeGroup K) • x).abv r) :=
    (locallyConstant_abv r).continuous.comp
      (show Continuous (fun k : K => ((1, k) : TimeGroup K) • x) by fun_prop)
  refine transport_induction hk (fun k => (((1, k) : TimeGroup K) • x).abv r = y.abv r)
    (isClosed_eq hc continuous_const) ?_
  rintro ⟨t, k'⟩ rfl
  change (((1, k') : TimeGroup K) • x).abv r = _
  rw [show (t, k') = (t, 1) * (1, k') by simp, mul_smul, abv_time_smul]

lemma gal_transport {k : K} (hk : k ∈ transport x y) (r : AlgClosure ℚ) :
    y.abv (GalCompact.gal K k r) = x.abv r := by
  rw [← abv_transport hk]
  exact x.abv_smul (1, k) r

private lemma exists_transport_one (h : x.abv = y.abv) :
    ∃ k ∈ transport x y, GalCompact.gal K k = 1 := by
  change 1 ∈ GalCompact.gal K '' transport x y
  have hc : IsClosed (GalCompact.gal K '' transport x y) :=
    ((isClosed_transport x y).isCompact.image (GalCompact.gal K).continuous).isClosed
  rw [← hc.closure_eq, mem_closure_iff_nhds]
  intro s hs
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ..).mp hs
  have := NumberField.of_module_finite ℚ E
  let ι := ClosureHom.ofEmb (algebraMap ℚ E) E.val.toRingHom E.val.commutes
  have hp := place_eq_of_abv_eq h ι
  obtain ⟨z, hz⟩ := (place_eq_place ..).mp hp
  have hm := mem_transport _ hz
  refine ⟨GalCompact.gal K z.2, hsub ?_, z.2, hm, rfl⟩
  have hr : GalCompact.gal K z.2 ∈ ι.range :=
    (mem_KF ..).mp z.2.2
  rw [ι.mem_range_iff ι.finite, show ι.emb ι.finite = _ from ClosureHom.ofEmb_emb ..] at hr
  exact (E.mem_fixingSubgroup_iff _).mpr (fun r h => hr ⟨r, h⟩)

theorem exists_transport (σ : AbsGal ℚ)
    (h : ∀ r, y.abv (σ r) = x.abv r) :
    ∃ k ∈ transport x y, GalCompact.gal K k = σ := by
  obtain ⟨z, rfl⟩ := TimeGroup.gal_surjective K σ
  have e : (z • x).abv = y.abv := by
    ext r
    obtain ⟨r, rfl⟩ := (TimeGroup.gal K z).surjective r
    rw [h, abv_smul]
  obtain ⟨k, hk, hk1⟩ := exists_transport_one e
  exact ⟨k * z.2, mul_mem_transport hk (mem_transport z rfl), by
    rw [map_mul, hk1, one_mul]
    rfl⟩

end OAI.NumberTheory.Langlands.PlacePt
