module

public import OAI.Yamabe.TorusCap.ChamberDegree.SignedExterior
import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorIdentities
import OAI.Yamabe.TorusCap.ChamberDegree.RowIdentities
import OAI.Yamabe.TorusCap.Chambers.Chamber
import OAI.Yamabe.TorusCap.RelativeDegree
import OAI.Yamabe.Degree.AbsoluteDegree
import OAI.Yamabe.Degree.FamilyContinuity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Flag degree over a closed chamber

Under the exterior degree hypotheses, `flagDegree_const` proves constancy on each closed chamber
of the flag-test degree, an `Option ℕ`: absolute degree, defined for index zero and
orientable problem. Also the signed degree if given compatible complex structures.
This lets us transport them between singular and regular labels.

We first work abstractly. In a `FamilyOfRows` the interior problem and allowed gauge group
are fixed; only the affine boundary row condition and the guard (cutting out the
solutions to count) may vary. Continuity of row conditions is specified by projectors
on a fixed trace space. Write the condition on trace x at parameter t as

    Lₜ(x - refₜ) = 0

with Lₜ a continuous linear map. Both refₜ and Pₜ = Sₜ ∘ Lₜ vary continuously,
where Sₜ is a continuous linear right inverse of Lₜ. This setup allows the row
target to depend on t without specifying a total-space topology. Near c we fix the
target by using L_c ∘ Pₜ instead of Lₜ; this is an equivariant target isomorphism
applied to Lₜ. This replacement preserves the absolute degree, including definedness.
The argument works also for signed counts, with Lₜ and Sₜ complex linear so the
isomorphism is too.
Over a local path we now have a fixed-target problem with appropriate continuity,
isolation and compactness, so can apply homotopy invariance.
-/

namespace OAI

namespace Yamabe.TorusCap.ChamberDegree.Projected

open Function

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
  [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]

theorem one_sub_bijective (p q : X →L[ℝ] X) (hd : dist p q < 1) :
    Bijective (1 - (p - q) : X →L[ℝ] X) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  rw [dist_eq_norm] at hd
  exact (Units.oneSub _ hd).isUnit

/-- If projectors are nearby, the second linear row is CLE-equivalent to its projector
post-composed with the first linear row. Thus targets can be identified locally. -/
theorem exists_equiv
    {l : X →L[ℝ] Y} {i : Y →L[ℝ] X} {m : X →L[ℝ] Z} {j : Z →L[ℝ] X}
    (hi : ∀ y, l (i y) = y) (hj : ∀ z, m (j z) = z)
    (hd : dist (i.comp l) (j.comp m) < 1) :
    ∃ e : Z ≃L[ℝ] Y, ∀ z, e z = l (j z) := by
  refine ⟨.ofBijective (l.comp j) ?_ ?_, fun _ => rfl⟩
  · rw [LinearMap.ker_eq_bot']
    intro z hz
    change l (j z) = 0 at hz
    rw [← hj z, ← map_zero m]
    apply congrArg m
    rw [dist_comm] at hd
    apply (one_sub_bijective _ _ hd).injective
    rw [map_zero]
    change j z - (j (m (j z)) - i (l (j z))) = 0
    rw [hj, hz, map_zero, sub_zero, sub_self]
  · rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := (one_sub_bijective _ _ hd).surjective (i y)
    refine ⟨m x, ?_⟩
    rw [← hi y, ← hx]
    change l (j (m x)) = l (x - (i (l x) - j (m x)))
    rw [map_sub, map_sub, hi, sub_sub_cancel]

open scoped unitInterval Topology

/-- Reduce constancy over a chamber to paths on which an operator stays within distance 1
of a fixed value. -/
theorem const_of_paths {T W D : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] [LocallyPathConnectedSpace T] [PseudoMetricSpace W]
    {proj : T → W} {deg : T → D}
    (hp : Continuous proj)
    (h : ∀ t : T, ∀ a : I → T, Continuous a → (∀ s, dist (proj t) (proj (a s)) < 1) →
      deg (a 0) = deg (a 1)) :
    ∀ t u : T, deg t = deg u := by
  apply IsLocallyConstant.apply_eq_of_preconnectedSpace
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  have ht : {u | dist (proj t) (proj u) < 1} ∈ 𝓝 t :=
    (isOpen_lt (continuous_const.dist hp) continuous_const).mem_nhds
      (by simpa only [Set.mem_ofPred_eq, dist_self] using zero_lt_one)
  filter_upwards [pathComponentIn_mem_nhds ht] with u hu
  obtain ⟨a, ha⟩ := hu
  simpa only [Path.target, Path.source] using (h t a a.continuous ha).symm

end Yamabe.TorusCap.ChamberDegree.Projected

namespace Yamabe.TorusCap.ChamberDegree.Projected

open Function Set Filter Topology Yamabe.Gauge Yamabe.Degree Yamabe.Manifolds
open scoped unitInterval ContDiff

variable {p : BoundaryAction} {w : BoundarySubgroup p} {T : Type} [TopologicalSpace T]

/--
A family of equivariant problems with boundary rows, with targets allowed to vary. Continuity is
specified via continuous projectors representing the linear boundary rows. The guard in
parameter × configuration space determines the counted zeros K t.
-/
structure FamilyOfRows (w : BoundarySubgroup p) (i : InteriorProblem p) (T : Type)
    [TopologicalSpace T] where
  req : T → BoundaryTarget w
  row : (t : T) → p.TraceSpace → (req t).Target
  K : T → Set i.Configurations
  good : i.IsEquivariantProblem
  fredholm (t) : i.Fredholm (req t) (row t)
  isolatedLocus_at (t) : IsolatedLocus (i.constrainedAction w) (i.equationWithTrace (row t)) (K t)
  ref : T → p.TraceSpace
  L : (t : T) → (p.TraceSpace →L[ℝ] (req t).Target)
  S : (t : T) → ((req t).Target →L[ℝ] p.TraceSpace)
  split (t x) : L t (S t x) = x
  equiv_L (t g x) : L t (p.action.lin (w.traceHom g) x) = (req t).representation.lin g (L t x)
  equiv_S (t g x) : S t ((req t).representation.lin g x) = p.action.lin (w.traceHom g) (S t x)
  P : T → (p.TraceSpace →L[ℝ] p.TraceSpace)
  P_eq (t) : P t = (S t).comp (L t)
  continuous_reference : Continuous ref
  continuous_P : Continuous P
  row_eq (t x) : row t x = L t (x - ref t)
  gate : Set (T × i.Configurations)
  open_gate : IsOpen gate
  mem (t x) : x ∈ K t ↔ i.equationWithTrace (row t) x = 0 ∧ (t, x) ∈ gate
  upper (t) : UpperCompact (fun s => (i.constrainedAction w).orbitProjection '' K s) t

namespace FamilyOfRows

variable {i : InteriorProblem p} (d : FamilyOfRows w i T)

/-- Fix the target on a local patch centered at c. The row for t is recovered up to
equivariant target CLE, but we don't need any continuity assertion on this recovery
(there isn't explicit topology on the varying targets). -/
noncomputable def fixed (c t : T) : i.Configurations → i.EquationSpace × (d.req c).Target :=
  i.equationWithTrace fun x => d.L c (d.P t (x - d.ref t))

lemma post (c t : T) (hd : dist (d.P c) (d.P t) < 1) :
    ∃ e : (i.EquationSpace × (d.req t).Target) ≃L[ℝ] (i.EquationSpace × (d.req c).Target),
      (∀ g y, e ((i.constrainedRepresentation (d.req t)).lin g y) = (i.constrainedRepresentation (d.req c)).lin g (e y)) ∧
      (∀ x, e (i.equationWithTrace (d.row t) x) = d.fixed c t x) ∧
      ∀ y, e y = (y.1, d.L c (d.S t y.2)) := by
  rw [d.P_eq, d.P_eq] at hd
  obtain ⟨f, hf⟩ := exists_equiv (d.split c) (d.split t) hd
  refine ⟨(ContinuousLinearEquiv.refl ℝ i.EquationSpace).prodCongr f,
    ?_, ?_, fun y => Prod.ext rfl (hf y.2)⟩
  · rintro g ⟨y, z⟩
    refine Prod.ext rfl ?_
    change f ((d.req t).representation.lin (i.gw w g) z) = (d.req c).representation.lin (i.gw w g) (f z)
    rw [hf, hf, d.equiv_S, d.equiv_L]
  · intro x
    refine Prod.ext rfl ?_
    change f (d.row t (i.traceMap x)) = d.L c (d.P t (i.traceMap x - d.ref t))
    rw [d.row_eq, hf, d.P_eq]
    rfl

lemma family (c : T) (a : I → T) (ha : Continuous a) (s x) :
    SmoothFamilyAt (d.fixed c ∘ a) s x := by
  let f (b : (p.TraceSpace →L[ℝ] p.TraceSpace) × p.TraceSpace) (x : i.Configurations) :=
    (i.equation x, d.L c (b.1 (i.traceMap x - b.2)))
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    (d.good.contDiff_f.comp contDiff_snd).prodMk <|
      (d.L c).contDiff.comp <|
        contDiff_fst.fst.clm_apply ((d.good.contDiff_tr.comp contDiff_snd).sub contDiff_fst.snd)
  have hp := (d.continuous_P.prodMk d.continuous_reference).comp ha
  exact (SmoothFamilyAt.of_contDiffAt hf.contDiffAt).comp_param hp.continuousAt

lemma zero_fixed (c t : T) (hd : dist (d.P c) (d.P t) < 1) (x) :
    d.fixed c t x = 0 ↔ i.equationWithTrace (d.row t) x = 0 := by
  obtain ⟨e, _, he, _⟩ := d.post c t hd
  rw [← he, map_eq_zero_iff e e.injective]

lemma isolatedFamilyAt_fixed (c : T) (a : I → T) (ha : Continuous a)
    (hd : ∀ s, dist (d.P c) (d.P (a s)) < 1) (s) :
    IsolatedFamilyAt (i.constrainedAction w) (d.fixed c ∘ a) (d.K ∘ a) s := by
  have hh := d.isolatedLocus_at (a s)
  refine ⟨⟨hh.stable, fun x hx => (d.zero_fixed _ _ (hd s) x).mpr (hh.zero x hx),
    hh.free, hh.compact, ?_⟩, ?_, ⟨hh.compact, ?_⟩⟩
  · intro x hx
    filter_upwards [hh.isolated x hx] with y hy h
    exact hy ((d.zero_fixed _ _ (hd s) y).mp h)
  · intro x hx
    have h : Continuous (fun z : I × i.Configurations => (a z.1, z.2)) :=
      (ha.comp continuous_fst).prodMk continuous_snd
    have hn := d.open_gate.mem_nhds ((d.mem (a s) x).mp hx).2
    filter_upwards [h.continuousAt (x := (s, x)) hn] with z hz h0
    exact (d.mem (a z.1) z.2).mpr ⟨(d.zero_fixed _ _ (hd z.1) z.2).mp h0, hz⟩
  · intro U hU hsub
    exact ha.continuousAt.eventually ((d.upper (a s)).2 U hU hsub)

lemma global_fixed (c t : T) (hd : dist (d.P c) (d.P t) < 1) :
    ∃ n, FredholmEquation (i.constrainedAction w) (i.constrainedRepresentation (d.req c)) (d.fixed c t) n := by
  obtain ⟨n, hn⟩ := d.fredholm t
  obtain ⟨e, he, he', _⟩ := d.post c t hd
  exact ⟨n, hn.post e he he'⟩

variable [PreconnectedSpace T] [LocallyPathConnectedSpace T]

/-- A walk transports definedness and absolute degree along the parameter space. -/
theorem constant :
    ∀ t u, i.deg? (d.req t) (d.row t) (d.K t) = i.deg? (d.req u) (d.row u) (d.K u) := by
  apply const_of_paths (deg := fun t => i.deg? (d.req t) (d.row t) (d.K t)) d.continuous_P
  intro c a ha hd
  let act := i.constrainedAction w
  let rep := i.constrainedRepresentation (d.req c)
  have heq (s) :
      i.deg? (d.req (a s)) (d.row (a s)) (d.K (a s)) =
        absDegree? act rep (d.fixed c (a s)) (d.K (a s)) := by
    obtain ⟨n, hn⟩ := d.fredholm (a s)
    obtain ⟨e, he, he', _⟩ := d.post c (a s) (hd s)
    exact absDegree?_post hn (d.isolatedLocus_at (a s)) e he he'
  rw [heq, heq]
  exact absDegree?_family (fun s => d.global_fixed c (a s) (hd s))
    (d.family c a ha) (d.isolatedFamilyAt_fixed c a ha hd) 0 1

/-- Signed constancy. -/
theorem signedDegree_constant
    {jpG : ComplexStructure (Lie p.GaugeGroup)} {jpTr : ComplexStructure p.TraceSpace}
    (ji : i.ComplexData jpG jpTr) (jw : w.ComplexData jpG)
    (jd : (t : T) → ComplexStructure (d.req t).Target)
    (hL : ∀ t v, d.L t (jpTr v) = jd t (d.L t v))
    (hS : ∀ t v, d.S t (jd t v) = jpTr (d.S t v))
    (hs : ∀ t, EssentiallyComplexSymbol (i.constrainedAction w) (i.equationWithTrace (d.row t))
      (ji.gauge jw) ji.fieldStructure (ji.equationStructure.prod (jd t))) :
    let deg := fun t => i.signedDegree ji jw (d.req t) (d.row t) (jd t) (d.K t)
    ∀ t u, deg t = deg u := by
  intro deg
  apply const_of_paths (deg := deg) d.continuous_P
  intro c a ha hd
  let act := i.constrainedAction w
  let rep := i.constrainedRepresentation (d.req c)
  let jg := ji.gauge jw
  let jy := fun t => ji.equationStructure.prod (jd t)
  have heq (s) :
      deg (a s) = complexDegree act rep (d.fixed c (a s)) (d.K (a s)) jg ji.fieldStructure (jy c) ∧
      EssentiallyComplexSymbol act (d.fixed c (a s)) jg ji.fieldStructure (jy c) := by
    obtain ⟨n, hn⟩ := d.fredholm (a s)
    obtain ⟨e, he, he', he_eq⟩ := d.post c (a s) (hd s)
    have hj (y) : e (jy (a s) y) = jy c (e y) := by
      rw [he_eq, he_eq]
      simp only [jy, ComplexStructure.prod_apply, hS, hL]
    exact ⟨complexDegree_post hn (d.isolatedLocus_at (a s)) e he he' (hs _) hj,
      (hs _).post hn.sm e he' hj⟩
  rw [(heq 0).1, (heq 1).1]
  exact complexDegree_family (fun s => d.global_fixed c (a s) (hd s))
    (d.family c a ha) (d.isolatedFamilyAt_fixed c a ha hd) (fun s => (heq s).2) 0 1

end FamilyOfRows
end Yamabe.TorusCap.ChamberDegree.Projected

open Yamabe.TorusCap.ChamberDegree.Projected
open Filter Topology

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData.DegreeHypotheses
open Yamabe.Monopole Yamabe.TorusCap.Chambers

/-- Absolute flag degree (including definedness) and also the signed
degree (for each complex datum) are constant over each closed chamber. -/
public theorem flagDegree_const {D : ExteriorData} (hD : D.DegreeHypotheses) (c : Chamber)
    {t u : TorusAngles} (ht : t ∈ c.cell) (hu : u ∈ c.cell) :
    D.flagDegree c t = D.flagDegree c u ∧
    ∀ j, D.signedFlagDegree j c t = D.signedFlagDegree j c u := by
  let d : FamilyOfRows torusSubgroup D.i c.cell := {
    req := fun t => flagBoundaryTarget c t
    row := fun t => flagRow c t
    K := fun t => D.flagSol c t
    good := hD.good
    fredholm := fun t => hD.fredholm_flag c t
    isolatedLocus_at := fun t => hD.isolatedLocus_with_constraint c t.property
    ref := fun t => referenceTrace t
    L := fun t => flagLin c t
    S := fun t => flagIncl c t
    split := fun t => flagLin_flagIncl c t
    equiv_L := fun t => flagLin_equiv c t
    equiv_S := fun t => flagIncl_equiv c t
    P_eq := fun _ => rfl
    P := fun t => reject c t
    continuous_reference := referenceTrace.continuous.comp continuous_subtype_val
    continuous_P := (continuousOn_reject c).domRestrict
    row_eq := fun _ _ => rfl
    gate := {z | z.2 ∈ D.U z.1}
    open_gate := hD.openU.preimage <|
      show Continuous (fun z : c.cell × D.i.Configurations =>
        ((⟨z.1, z.1.property.1⟩ : alcove), z.2)) from
        (continuous_fst.subtype_val.subtype_mk _).prodMk continuous_snd
    mem := fun _ _ => and_comm
    upper := hD.flag_upper c
  }
  have := Subtype.preconnectedSpace c.convex_cell.isPreconnected
  have := c.convex_cell.locallyPathConnectedSpace
  refine ⟨d.constant ⟨t, ht⟩ ⟨u, hu⟩, fun j => ?_⟩
  exact d.signedDegree_constant j parallelTorusStructure (fun t => flagStructure c t)
    (fun t => flagLin_traceStructure c t) (fun t => flagIncl_flagStructure c t)
    (fun t => hD.symbol_flag j c t) ⟨t, ht⟩ ⟨u, hu⟩

end Yamabe.TorusCap.ChamberDegree.ExteriorData.DegreeHypotheses

end OAI
