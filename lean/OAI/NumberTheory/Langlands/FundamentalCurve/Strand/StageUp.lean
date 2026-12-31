module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Breeze
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.StandsUp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Averaging

/-! Lifting a stage from trivial level, by symmetry of cheap captures. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open MeasureTheory.Langlands
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Tower.Level Topology WireSys.SubRightAct

variable {M : T.Level} [B.Valid] [T.Valid] [HaveSpectrum]

lemma lens_restrict [EvalPointKit B.R] (h : L ≤ M)
    {v : B.R.Place} (A : Lens L v) (D : Lens M v) :
    restrictPt h ∘ D.f = A.f := by
  funext e
  apply Pt.injective
  have d : (D.f e).toPoint = M.tangent e :=
    Point.ext fun X => (D.read ..).trans (isTangent_restrict (realizer M).toMap _ _ X).symm
  have a : (A.f e).toPoint = L.tangent e :=
    Point.ext fun X => (A.read ..).trans (isTangent_restrict (realizer L).toMap _ _ X).symm
  rw [Function.comp_apply,toPoint_restrictPt,d,a,restrict_tangent]

variable [Subsingleton L.K]

lemma quotientTrivial (h : L ≤ M) : IsQuotientMap (restrictPt h) := by
  refine IsOpenMap.isQuotientMap ?_ (continuous_restrictPt h) (surjective_restrictPt h)
  rw [isOpenMap_iff_nhds_le]
  intro x
  have s := (L.structured.orbit (restrictPt h x)).nhds_le 1
  rw [one_smul] at s
  let f : L.Z → M.Pt := fun z => ((z.1,1) : M.Z) • x
  have c : Continuous f := by unfold f; fun_prop
  have t := c.tendsto 1
  rw [show f 1 = x from one_smul M.Z x] at t
  have e : restrictPt h ∘ f = fun z => z • restrictPt h x := by
    funext z
    unfold f
    rw [Function.comp_apply, restrictPt_smul]
    exact congrArg (· • _) (Prod.ext rfl (Subsingleton.elim ..))
  rw [← e, ← Filter.map_map] at s
  exact s.trans (Filter.map_mono t)

lemma Stage.up [HaveCompact] [SecondCountableTopology M.K]
    [ResolutionAPI false] [BasedUniqueAPI] [Wind L] [Wind M] [TowerCompletionAPI]
    [SlopeTensor B.R] [EvalPointKit B.R]
    {p : Set L.Pt → B.R.Place} (k : Stage p) (h : L ≤ M) :
    Stage (standsUp h p) := by
  have S := k.toStand.up h
  have r := folds_restrictPt h
  refine ⟨S, ?_⟩
  intro V c
  obtain ⟨U,d,rfl⟩ : ∃ U, Cell U ∧ restrictPt h ⁻¹' U = V := ⟨_,r.cell_post c⟩
  obtain ⟨D⟩ := (S.cheap c).lens c
  obtain ⟨A,a⟩ : ∃ A : Lens L (standsUp h p (restrictPt h ⁻¹' U)), A.Fits U := by
    rw [standsUp,image_preimage_eq _ r.surj]
    exact k.lights d
  let j : M.K → M.Z := fun g => (1,g)
  have eq (g) : (j g • ·) ⁻¹' (restrictPt h ⁻¹' U) = restrictPt h ⁻¹' U := by
    have z : TimeGroup.map (projOfLE h) (j g) = 1 := Prod.ext rfl (Subsingleton.elim ..)
    ext
    simp only [mem_preimage,r.acts,z,one_smul]
  have : IsFiniteMeasure ((eta M).restrict (restrictPt h ⁻¹' U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact c.finite⟩
  refine ⟨D,invariant_unique (quotientTrivial h) (haarProb M.K) (fun g => (j g • ·))
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have cj : Continuous j := continuous_const.prodMk continuous_id
    exact (cj.comp continuous_fst).smul continuous_snd
  · intro g w x
    rw [show j (g*w) = j g * j w from Prod.ext (one_mul _).symm rfl, mul_smul]
  · intro x y e
    obtain ⟨z,hz,rfl⟩ := (quotientPoints h).fiber_restrict e
    exact ⟨z.2, congrArg (· • x) (Prod.ext (congrArg Prod.fst hz).symm rfl)⟩
  · intro g
    exact (S.cheap c).inv_lens c D (j g)
      (show (1 : M.Z).scale = 1 from TimeGroup.scale_one) (eq _)
  · intro g
    have q := (eta_inv (j g)).restrict_preimage c.measurable
    rw [eq] at q
    exact q.map_eq
  · rw [Measure.map_map r.cont.measurable D.cont.measurable,
      lens_restrict h A D, (r.preserving.restrict_preimage d.measurable).map_eq]
    exact a

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
