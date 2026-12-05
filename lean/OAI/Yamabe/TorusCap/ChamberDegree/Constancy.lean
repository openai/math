module

public import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorFlag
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

namespace OAI

/-!
# Flag degree over a closed chamber

Along the closed chamber, the affine flag row spaces in fixed boundary gauge vary,
with linear parts represented by a continuous family of projectors (same kernel). We
identify targets locally by composing projections and apply homotopy invariance.
-/

set_option autoImplicit false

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

/-- Reduce constancy over a chamber to paths on which an operator varies by less than 1. -/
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
A family of equivariant boundary tests, with targets allowed to vary. Continuity is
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
  J : (t : T) → ((req t).Target →L[ℝ] p.TraceSpace)
  split (t x) : L t (J t x) = x
  equiv_L (t g x) : L t (p.action.lin (w.traceHom g) x) = (req t).representation.lin g (L t x)
  equiv_J (t g x) : J t ((req t).representation.lin g x) = p.action.lin (w.traceHom g) (J t x)
  P : T → (p.TraceSpace →L[ℝ] p.TraceSpace)
  P_eq (t) : P t = (J t).comp (L t)
  continuous_reference : Continuous ref
  continuous_P : Continuous P
  row_eq (t x) : row t x = L t (x - ref t)
  isolatingSet : Set (T × i.Configurations)
  isOpen_isolatingSet : IsOpen isolatingSet
  mem (t x) : x ∈ K t ↔ i.equationWithTrace (row t) x = 0 ∧ (t, x) ∈ isolatingSet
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
      d.fixed c t = e ∘ i.equationWithTrace (d.row t) := by
  rw [d.P_eq, d.P_eq] at hd
  obtain ⟨f, hf⟩ := exists_equiv (d.split c) (d.split t) hd
  refine ⟨(ContinuousLinearEquiv.refl ℝ i.EquationSpace).prodCongr f, ?_, ?_⟩
  · rintro g ⟨y, z⟩
    refine Prod.ext rfl ?_
    change f ((d.req t).representation.lin (i.gw w g) z) = (d.req c).representation.lin (i.gw w g) (f z)
    rw [hf, hf, d.equiv_J, d.equiv_L]
  · funext x
    refine Prod.ext rfl ?_
    change d.L c (d.P t (i.traceMap x - d.ref t)) = f (d.row t (i.traceMap x))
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
  obtain ⟨e, _, he⟩ := d.post c t hd
  rw [he, comp_apply, map_eq_zero_iff e e.injective]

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
    have hn := d.isOpen_isolatingSet.mem_nhds ((d.mem (a s) x).mp hx).2
    filter_upwards [h.continuousAt (x := (s, x)) hn] with z hz h0
    exact (d.mem (a z.1) z.2).mpr ⟨(d.zero_fixed _ _ (hd z.1) z.2).mp h0, hz⟩
  · intro U hU hsub
    exact ha.continuousAt.eventually ((d.upper (a s)).2 U hU hsub)

/-- A walk transports definedness and absolute degree along the parameter space. -/
theorem constant [PreconnectedSpace T] [LocallyPathConnectedSpace T] :
    ∀ t u, i.deg? (d.req t) (d.row t) (d.K t) = i.deg? (d.req u) (d.row u) (d.K u) := by
  apply const_of_paths (deg := fun t => i.deg? (d.req t) (d.row t) (d.K t)) d.continuous_P
  intro c a ha hd
  let act := i.constrainedAction w
  let rep := i.constrainedRepresentation (d.req c)
  have hg (s) : ∃ n, FredholmEquation act rep (d.fixed c (a s)) n := by
    obtain ⟨n, hn⟩ := d.fredholm (a s)
    obtain ⟨e, he, he'⟩ := d.post c (a s) (hd s)
    rw [he']
    exact ⟨n, hn.post e he (fun _ => rfl)⟩
  have heq (s) :
      i.deg? (d.req (a s)) (d.row (a s)) (d.K (a s)) =
        absDegree? act rep (d.fixed c (a s)) (d.K (a s)) := by
    obtain ⟨n, hn⟩ := d.fredholm (a s)
    obtain ⟨e, he, he'⟩ := d.post c (a s) (hd s)
    rw [he']
    exact absDegree?_post hn (d.isolatedLocus_at (a s)) e he (fun _ => rfl)
  rw [heq, heq]
  exact absDegree?_family hg (d.family c a ha) (d.isolatedFamilyAt_fixed c a ha hd) 0 1

end FamilyOfRows
end Yamabe.TorusCap.ChamberDegree.Projected

open Yamabe.TorusCap.ChamberDegree.Projected
open Filter Topology

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData.DegreeHypotheses
open Yamabe.Monopole Yamabe.TorusCap.Chambers

/-- Absolute flag degree, including definedness, is constant over each closed chamber. -/
public theorem flagDegree_const {D : ExteriorData} (hD : D.DegreeHypotheses) (c : Chamber)
    {t u : TorusAngles} (ht : t ∈ c.cell) (hu : u ∈ c.cell) :
    D.flagDegree c t = D.flagDegree c u := by
  let d : FamilyOfRows torusSubgroup D.i c.cell := {
    req := fun t => flagBoundaryTarget c t
    row := fun t => flagRow c t
    K := fun t => D.flagSol c t
    good := hD.good
    fredholm := fun t => hD.fredholm_flag c t
    isolatedLocus_at := fun t => hD.isolatedLocus_with_constraint c t.property
    ref := fun t => referenceTrace t
    L := fun t => flagLin c t
    J := fun t => flagIncl c t
    split := fun t => flagLin_flagIncl c t
    equiv_L := fun t => flagLin_equiv c t
    equiv_J := fun t => flagIncl_equiv c t
    P_eq := fun _ => rfl
    P := fun t => reject c t
    continuous_reference := referenceTrace.continuous.comp continuous_subtype_val
    continuous_P := (continuousOn_reject c).domRestrict
    row_eq := fun _ _ => rfl
    isolatingSet := {z | z.2 ∈ D.U z.1}
    isOpen_isolatingSet := hD.openU.preimage <|
      show Continuous (fun z : c.cell × D.i.Configurations =>
        ((⟨z.1, z.1.property.1⟩ : alcove), z.2)) from
        (continuous_fst.subtype_val.subtype_mk _).prodMk continuous_snd
    mem := fun _ _ => and_comm
    upper := hD.flag_upper c
  }
  have := Subtype.preconnectedSpace c.convex_cell.isPreconnected
  have := c.convex_cell.locallyPathConnectedSpace
  exact d.constant ⟨t, ht⟩ ⟨u, hu⟩

end Yamabe.TorusCap.ChamberDegree.ExteriorData.DegreeHypotheses

end OAI
