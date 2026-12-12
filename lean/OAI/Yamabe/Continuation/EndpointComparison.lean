module

public import OAI.Yamabe.Continuation.StabilizationStep
public import OAI.Yamabe.Cohomology.Trace
import OAI.Yamabe.Cohomology.PoincareDuality
import OAI.Yamabe.Degree.SignedDegree
import OAI.Yamabe.Degree.CokernelSpanning
import OAI.Yamabe.Degree.TransversePaths
import OAI.Yamabe.Degree.PathInvariance
import OAI.Yamabe.Cohomology.SupportedHomotopy

/-!
The absolute degree is the absolute value of a cohomological trace. Equality of the endpoint
traces gives equality of the counts.
-/

namespace OAI

noncomputable section

namespace Yamabe.Continuation.Endpoint
open Set Filter Topology
open scoped ContDiff
open Manifolds Gauge Fredholm Degree
open Yamabe.Cohomology.AlexanderSpanier

variable {Z P : Type} [TopologicalSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

abbrev restrict (π : C(Z, P)) (M : Set Z) : C(M, P) := ⟨_, π.continuous.comp continuous_subtype_val⟩

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Neighborhoods of a clean slice. -/
lemma nearby {π : C(Z, P)} {M : Set Z} {p : P} (hπ : IsProperMap π) (hM : IsOpen M)
    (hp : π ⁻¹' {p} ⊆ M) : ∀ᶠ p' in 𝓝 p, π ⁻¹' {p'} ⊆ M := by
  exact (hπ.isClosedMap.eventually_nhds_fiber (p := (· ∈ M)) p
    (fun _ hx => hM.mem_nhds (hp hx))).mono fun _ h _ => h _

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma upper {π : C(Z, P)} {M : Set Z} {p : P} (hπ : IsProperMap π) (hM : IsOpen M)
    (hp : π ⁻¹' {p} ⊆ M) {Q : Type} [TopologicalSpace Q] {q : M → Q} (hq : Continuous q) :
    UpperCompact (fun p' => q '' ((restrict π M) ⁻¹' {p'})) p := by
  constructor
  · apply IsCompact.image _ hq
    have him : Subtype.val '' ((restrict π M) ⁻¹' {p}) = π ⁻¹' {p} :=
      Subset.antisymm (by rintro _ ⟨_, hx, rfl⟩; exact hx)
        (fun x hx => ⟨⟨x, hp hx⟩, hx, rfl⟩)
    rw [IsEmbedding.subtypeVal.isCompact_iff, him]
    exact hπ.isCompact_preimage isCompact_singleton
  · intro U hU h
    have him := hM.isOpenMap_subtype_val _ (hU.preimage hq)
    refine (nearby hπ him ?_).mono ?_
    · intro x hx
      exact ⟨⟨x, hp hx⟩, h ⟨_, hx, rfl⟩, rfl⟩
    · rintro p' h' _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := h' (a := x.val) hx
      have e : y = x := Subtype.ext hyx
      subst y
      exact hy

/-- Trace vanishes on restrictions of compactly supported coboundaries supported in M.
The compactly supported primitive may spill out of M, so this does not follow
just from the usual properties of the trace. -/
def TraceVanish {M : Set Z} {d : ℤ} (t : TraceAtlas d M) (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  ∀ b : cochainComplex Z, (cochainComplex Z).HasDegree (Module.finrank ℝ P - 1) b → IsCompact (supp b) →
    supp ((cochainComplex Z).d b) ⊆ M →
    t.trace (cochainComplex.pull ⟨Subtype.val, continuous_subtype_val⟩ ((cochainComplex Z).d b)) = 0

/-- The two pullbacks of point cocycles differ by a compactly supported
coboundary on the total space, so after restriction their traces agree. -/
lemma trace_eq {π : C(Z, P)} {M : Set Z} {d : ℤ} (t : TraceAtlas d M)
    (o : LinearOrientation P) (hπ : IsProperMap π) {p e : P}
    (hp : π ⁻¹' {p} ⊆ M) (he : π ⁻¹' {e} ⊆ M)
    (hVan : TraceVanish t P) :
    t.trace (cochainComplex.pull (restrict π M) (thom o p)) = t.trace (cochainComplex.pull (restrict π M) (thom o e)) := by
  obtain ⟨b, hb, hd⟩ := (thom_move o p e).pull π
  have hs (r : P) : supp (cochainComplex.pull π (thom o r)) ⊆ π ⁻¹' {r} :=
    (supp_pull ..).trans (preimage_mono (supp_thom o r))
  have hd' : (cochainComplex Z).d ((cochainComplex Z).p (Module.finrank ℝ P - 1) b) =
      cochainComplex.pull π (thom o p) - cochainComplex.pull π (thom o e) := by
    rw [← (cochainComplex Z).pd, hd, map_sub]
    simp only [((is_thom o _).A_pull π).eq]
  let i : C(M, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  rw [← sub_eq_zero, ← map_sub, show restrict π M = π.comp i from rfl,
    cochainComplex.pull_comp, cochainComplex.pull_comp, ← map_sub, ← hd']
  apply hVan _ ((cochainComplex Z).hasDegree_p ..)
  · have hc : IsCompact (segment ℝ p e) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact (hπ.isCompact_preimage hc).of_isClosed_subset
      (isClosed_supp _) ((supp_p ..).trans hb)
  · rw [hd']
    exact (supp_sub ..).trans (union_subset ((hs p).trans hp) ((hs e).trans he))

section Generic
/-! Trace comparison applies independently of the induction on strata.

* Z is the total space, π the projection to parameter space P.
* M is the regular locus in the top layer. We use that M is open and
  models a regular moduli space (`OrientedFamily`): the map (π, q) embeds M
  as an open part of a parameterized solution set modulo gauge, with
  transversality and orientation.
* All that is needed about Z outside M is encoded in the properness,
  metrizability, endpoint, and trace vanishing hypotheses. -/

variable {π : C(Z, P)} {M : Set Z}

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {F : P → X → Y}
  {o : ∀ p, OrientationField a (F p)} {i : ℤ} {q : M → a.OrbitSpace}

abbrev graph (π : C(Z, P)) (q : M → a.OrbitSpace) : M → P × a.OrbitSpace :=
  fun z => (π z.val, q z)

/-- Configurations over the given parameter whose orbit belongs to M. -/
def K (π : C(Z, P)) (q : M → a.OrbitSpace) (p : P) : Set X :=
  {x | (p, a.orbitProjection x) ∈ range (graph π q)}

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] [LieGroup G] [CompleteSpace X] in
lemma image_K (π : C(Z, P)) (q : M → a.OrbitSpace) (p : P) :
    a.orbitProjection '' K π q p = q '' ((restrict π M) ⁻¹' {p}) := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨z, h⟩, rfl⟩
    exact ⟨z, (congrArg Prod.fst h : π z.val = p), congrArg Prod.snd h⟩
  · rintro _ ⟨z, h, rfl⟩
    exact ⟨_, ⟨z, Prod.ext h (Quotient.out_eq _).symm⟩, Quotient.out_eq _⟩

omit [CompleteSpace Y] in
omit [CompleteSpace X] in
omit [FiniteDimensional ℝ P] in
/-- At a parameter where the whole slice is regular, we meet the hypotheses
for local continuation of the degree: in particular the relevant gauge orbits
are upper compact by properness of π and continuity of q. -/
lemma familyAt (h : OrientedFamily a b F i (graph π q) o)
    (hs : ∀ p x, FamilyDataAt a b F o 0 p x)
    (hπ : IsProperMap π) (hM : IsOpen M)
    {p : P} (hp : π ⁻¹' {p} ⊆ M) :
    OrientedFamilyAt a b F (K π q) o p := by
  have hu : UpperCompact (fun p => a.orbitProjection '' K π q p) p := by
    simp_rw [image_K]
    exact upper hπ hM hp h.embedding.continuous.snd
  exact {
    stable := by
      intro g x hx
      change (p, a.orbitProjection _) ∈ range (graph π q)
      rw [a.q_act]
      exact hx
    zero := fun _ hx => (h.reg _ _ hx).zero
    free := fun _ hx => (h.reg _ _ hx).free
    compact := hu.1
    isolated := fun x hx =>
      ((tendsto_const_nhds (x := p)).prodMk_nhds tendsto_id).eventually (h.reg _ _ hx).isol
    isol_joint := fun _ hx => (h.reg _ _ hx).isol
    upper := hu
    aGood := h.aGood
    bGood := h.bGood
    equiv := h.equiv _
    sound := fun _ _ => Eventually.of_forall fun _ => hs ..
  }

/-- At a regular value (vertical surjectivity), the trace equals the signed degree.
We identify the finite fiber in M with the gauge orbits to reindex the sign sum;
`ε` uses the same orbit representatives as `signedCount`. -/
lemma trace_signed {d : ℤ} [TopologicalSpace.MetrizableSpace Z]
    (h : OrientedFamily a b F i (graph π q) o)
    (oP : LinearOrientation P) (dim : i + Module.finrank ℝ P = d) (hi : i = 0)
    {p : P} (hv : OrientedEquation a b (F p) (K π q p) (o p)) (hr : RegularZero (F p) (K π q p)) :
    (h.atlas oP dim).trace (cochainComplex.pull (restrict π M) (thom oP p)) =
      (degree a b (F p) (K π q p) (o p) : ℚ) := by
  have hij : BijOn q ((restrict π M) ⁻¹' {p}) (a.orbitProjection '' K π q p) := by
    rw [image_K]
    apply InjOn.bijOn_image
    intro x hx y hy hxy
    exact h.embedding.injective (Prod.ext ((show π x.val = p from hx).trans
      (show π y.val = p from hy).symm) hxy)
  have hf := hij.finite_iff_finite.mpr (hv.finite hr)
  let ε (z : M) : ℤˣ := (linearization a (F p) (Quotient.out (q z))).crossSign (o p _)
  have hd : degree a b (F p) (K π q p) (o p) = ∑ z ∈ hf.toFinset, (ε z : ℤ) := by
    rw [hv.degree_eq hr, signedCount, ← finsum_mem_eq_finite_toFinset_sum]
    exact (finsum_mem_eq_of_bijOn q hij fun _ _ => rfl).symm
  rw [hd, Int.cast_sum]
  apply (h.atlas oP dim).tr_signed (restrict π M) oP p ε hf
  intro z hz
  have hz' : graph π q z = (p, a.orbitProjection (Quotient.out (q z))) :=
    Prod.ext hz (Quotient.out_eq _).symm
  exact h.positive_proj oP dim hi hz' (hr _ ⟨z, hz'⟩)

/-- At a clean slice, read the absolute degree by trace; one can take the
trace at any clean parameter. -/
lemma absoluteDegree_trace {d : ℤ} [TopologicalSpace.MetrizableSpace Z]
    (h : OrientedFamily a b F i (graph π q) o) (oP : LinearOrientation P)
    (dim : i + Module.finrank ℝ P = d) (hi : i = 0)
    (hs : ∀ p x, FamilyDataAt a b F o i p x)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry F))
    {p e : P} (hg : FredholmEquation a b (F p) 0) (ho : Orientable a b (F p))
    (hπ : IsProperMap π) (hM : IsOpen M)
    (hp : π ⁻¹' {p} ⊆ M) (he : π ⁻¹' {e} ⊆ M)
    (hVan : TraceVanish (h.atlas oP dim) P) :
    (absoluteDegree a b (F p) (K π q p) : ℚ) = |(h.atlas oP dim).trace
      (cochainComplex.pull (restrict π M) (thom oP e))| := by
  subst i
  have hc : ContinuousOrientation a (F p) (o p) := fun x => (hs p x).soundAt.plim
  have hnear := nearby hπ hM hp
  have hfam := hnear.mono fun _ => familyAt h hs hπ hM
  have ht := family_transverse hfam
    (fun _ _ => Eventually.of_forall fun _ => hsmooth.contDiffAt)
    (fun _ hx => (h.reg _ _ hx).surj)
  have heq := eventually_degree_eq hfam
  have := Transversality.residual_neBot p
  obtain ⟨p', hr, hp', hf, heq⟩ :=
    (ht.and ((hnear.and (hfam.and heq)).filter_mono inf_le_left)).exists
  rw [hg.absoluteDegree_eq ho hfam.self_of_nhds.toIsolatedLocus hc, ← heq, Nat.cast_natAbs,
    Int.cast_abs, ← trace_signed h oP dim rfl hf.valid hr, trace_eq _ _ hπ hp' he hVan]

end Generic
end Yamabe.Continuation.Endpoint

namespace Yamabe.Continuation.LayerFamily.Comparison
open Set Topology Fredholm Degree Endpoint
open Yamabe.Cohomology.AlexanderSpanier

/-- If we have stabilized enough that both endpoint slices lie in the top
regular locus, and we have trace vanishing there as in `TraceVanish`,
then we have equality of counts. -/
public theorem count_eq_of_trace_vanish
    {I : Type} {S : LayerFamily I} (h : S.Comparison)
    (s : ParameterStage I) (o : LinearOrientation s.parameters)
    (hr : ∀ z : S.SolutionSpace s, z.p = 0 ∨ z.p = s.e → z.k = 0 ∧ z.reg)
    (hvan : ∀ b : cochainComplex (S.SolutionSpace s),
      (cochainComplex (S.SolutionSpace s)).HasDegree (h.state s o).n b → IsCompact (supp b) →
      supp ((cochainComplex (S.SolutionSpace s)).d b) ⊆ {z | z.k = 0 ∧ z.reg} →
      ∀ hg, ((h.state s o).atlas 0 hg).trace
        (cochainComplex.pull ⟨Subtype.val, continuous_subtype_val⟩ ((cochainComplex (S.SolutionSpace s)).d b)) = 0) :
    (S.layer 0).count 0 = (S.layer 0).count 1 := by
  let π : C(S.SolutionSpace s, s.parameters) := ⟨SolutionSpace.p, continuous_p⟩
  let M : Set (S.SolutionSpace s) := {z | z.k = 0 ∧ z.reg}
  have hM : IsOpen M := by
    have hop : IsOpen {z : S.SolutionSpace s | z.k = 0} := by
      simpa using (h.properFamily s).upper 0
    have hset : M = Subtype.val '' {z : {z : S.SolutionSpace s // z.k = 0} | z.val.reg} := by
      apply Subset.antisymm
      · exact fun z hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩
    rw [hset]
    exact hop.isOpenMap_subtype_val _ (h.regOpen s 0)
  let q (z : M) := (S.pq s 0 z).2
  have hg : 0 ≤ (S.layer 0).index := by unfold EquationLayer.index; rw [h.index]; decide
  let atlas := (h.orientedReg s 0 hg).atlas o rfl
  have := (h.properFamily s).metrizable
  have hp₀ : π ⁻¹' {0} ⊆ M := fun _ hz => hr _ (.inl hz)
  have aux (p : s.parameters) (hp : π ⁻¹' {p} ⊆ M) (t : ℝ)
      (he : (S.layer 0).eval s p = (S.layer 0).f t) :
      ((S.layer 0).count t : ℚ) = |atlas.trace (cochainComplex.pull (restrict π M) (thom o 0))| := by
    have hrK : (S.layer 0).roots t = K π q p := by
      apply Subset.antisymm
      · rintro x ⟨hx, hf⟩
        rw [← he] at hf
        let z : S.SolutionSpace s := ⟨p, 0, ⟨_, x, hx, rfl⟩, x, hx, rfl, hf⟩
        exact ⟨⟨z, hp rfl⟩, rfl⟩
      · rintro x ⟨z, hz⟩
        refine ⟨(h.regular_equations 0).mem_U (show _ = (z.val.cfg z.property.1).val from
          congrArg Prod.snd hz.symm), ?_⟩
        rw [← he]
        exact ((h.paramReg s 0).reg _ _ ⟨z, hz⟩).zero
    rw [EquationLayer.count, ← he, hrK]
    refine absoluteDegree_trace (q := q) (π := π) (h.orientedReg s 0 hg) o rfl h.index
      ((h.regular_equations 0).family_sound hg s) ((h.regular_equations 0).eval_smooth s) ?_ ?_
      (h.properFamily s).proper hM hp hp₀ (fun b hb hc hd => hvan b hb hc hd hg)
    · exact h.index ▸ (h.regular_equations 0).eval_global s p
    · apply (family_orientable ((h.regular_equations 0).eval_global s)
        (fun _ _ => ((h.regular_equations 0).family_sound hg s ..).familyC) 0 p).mp
      rw [EquationLayer.eval_zero]
      exact (h.regular_equations 0).orient hg
  apply Nat.cast_injective (R := ℚ)
  rw [aux 0 hp₀ 0 (EquationLayer.eval_zero _ s),
      aux s.e (fun _ hz => hr _ (.inr hz)) 1 (EquationLayer.eval_e _ s)]

end Yamabe.Continuation.LayerFamily.Comparison

end

end OAI
