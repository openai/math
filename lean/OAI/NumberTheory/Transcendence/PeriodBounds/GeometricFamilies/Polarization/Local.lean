module

import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Admissibility
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricWeights
import all OAI.NumberTheory.Transcendence.Geo.Analytic.DiskPropagation
import all OAI.NumberTheory.Transcendence.PeriodSystems.MarkedPolarizations
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
import all OAI.NumberTheory.Transcendence.Geo.Kahler.GaugePolar

/-!
# Polarizing a rail from a geometric presentation on a chart

Using `OAI.NumberTheory.Transcendence.PeriodSystems.AdmissiblePeriodSystem.Polar`. On a principal-open
chart suppose given a frame and period matrix making the fiber
systems geometric over the residue fields.

Via Baire, take a promotion witness: vector relations involving
the periods project from this fiber to the whole chart. Get a
polarizing graph at the witness rational over the residue field
in de Rham coordinates; hence it is monodromy stable, since we
can project vector membership to a new marking. It still polarizes
everywhere even beyond the chart by propagation.

Reuses/adapts code as well as method from that file.
Will also record a bridge from graded to pure conventions; see
`MarkedSystems.Polarizations.Glow`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GradedPolarizationLaws

open MarkedSystems Groups OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.PeriodSystems Matrix
variable {p : ℕ} [Fact p.Prime] {H J : Hall} {n : Type} [DecidableEq n] [Fintype n]

@[expose] public section

def residue (x : H.Mark) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (H.eval x))

def arch (P : Panel p H n) (x : H.Mark) (K : IntermediateField ℚ ℂ) : RSys K HT n :=
  ⟨(P.P x)⁻¹, (P.fiber x).action⟩

end

/-! ## Porting to museum bases -/

open AlgebraicGeometry CategoryTheory in
-- Adapts IteratedPeriods.SpreadProbes
private abbrev museum (H : Hall) : MarkedBase :=
  haveI : Smooth (SFT.aff H.E H.A).π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  { field := H.E
    field_le_qbar := le_algebraicClosure ..
    model := SFT.aff H.E H.A
    geometricallyConnected := by
      rw [Scheme.Hom.geometricallyConnected_iff_an (𝟙 (Sp H.E)) (Sp.pt (algebraMap H.E ℂ))]
      intro p
      have e := p.property
      rw [Scheme.pt.pt_id] at e
      rw [e]
      exact (Sol.ptHomeo _ _).connectedSpace_iff.mp (inferInstance : ConnectedSpace H.Pt)
    quasiProjective := MorphismProperty.of_isPullback ((SFT.aff H.E H.A).cart _).pb
      (IsQuasiProjective.of_affine (SFT.aff H.E H.A).π)
    Cover := H.Mark
    coveringPoint := Sol.ptHomeo _ _ ∘ H.loc
    covering := H.covering.homeomorph_comp _
    surj := (Sol.ptHomeo _ _).surjective.comp H.surjective }

open Analytic Filter Geo.Analytic
open scoped _root_.Topology

private lemma plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
    {a : E → H.Mark} {x} (hc : ContinuousAt a x) (ha : HolAt ((museum H).coveringPoint ∘ a) x) :
    Glass a x := by
  have pr : HolAt (H.loc ∘ a) x := by
    simpa [museum, Function.comp_def] using (Sol.regAt_ptHomeo_symm _).comp ha
  exact ⟨hc, fun b => ((Sol.regAt_apply _ b).comp pr).analyticAt⟩

private lemma stationary {V : HodgeSystem p H n} (h : V.Horizontal) :
    IsHorizontalWithConstantRanks (W := museum H) V.fiber where
  weight := V.weight
  rank i j s t := by
    rw [MHS.W_eq, MHS.W_eq, MHS.F_eq, MHS.F_eq, (V.fiber s).internal.part_inf,
      (V.fiber t).internal.part_inf]
    exact h.numbers s t _
  interior _ _ _ c a := (h.motion (plot c.self_of_nhds a)).horizontal

local instance : Plots H.Mark := (museum H).plots
local instance : CManifold H.Mark := (museum H).manifold

/-! ## Promotion of relations -/

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

private def glassy (P : Panel p H n) (x : H.Mark) := arch P x ⊤

open MatrixAnalytic
open scoped Matrix.Norms.Elementwise

-- Here and below adapt closely Geo.Analytic.DiskPropagation.
private lemma promotes_mem {P : Panel p H n} (a : P.Sound) (w : ℤ) (L : Lag n)
    (b : n ⊕ n → H.A) :
    PropagatesAlongHolomorphicDisks (fun v => H.eval v ∘ b ∈ prism w (glassy P v) L) := by
  intro D o c f hol V big s hs z hz
  let B t := (dup (glassy P (f t)).P (lamp w))⁻¹.val *ᵥ (H.eval (f t) ∘ b)
  have an : AnalyticOnNhd ℝ B D := by
    intro t ht
    have hp := plot (hol ht).continuousAt (((museum H).holIsoAt_coveringPoint _).holAt.comp (hol ht))
    have cmp : AnalyticAt ℂ (fun r => (glassy P (f r)).P.val) t :=
      analyticAt_matrix_iff.mpr (analyticAt_op_iff.mp (a.analyticAt_inv hp))
    exact (analytic_inv_GL (analytic_dup (lamp w) cmp.restrictScalars)).matrix_mulVec
      (AnalyticAt.pi fun i => (hp.hol (b i)).restrictScalars)
  rw [prism, mem_glSub]
  change B z ∈ L
  rw [← dotPerp_dotPerp L, mem_dotPerp]
  intro y hy
  rw [dotProduct_comm]
  exact Big.identity big s o c (fun _ h => analyticAt_const.dotProduct (an _ h))
    (fun _ _ => analyticAt_const)
    (fun t ht => mem_dotPerp.mp hy _ ((mem_glSub _ _).mp (hs t ht))) hz

private def bright (V : HodgeSystem p H n) (w : ℤ) (L : Lag n) (v : H.Mark) :=
  Paint w ((V.fiber v).W (w-1)) ((V.fiber v).W w) (V.fiber v).action L

private lemma promoted {P : Panel p H n} (a : P.Sound) (h : P.Horizontal) (w : ℤ) :
    ∃ u : H.Mark, ∀ L : Lag n, DefinedOver ℚ (SetLike.coe L) →
      (bright P.toHodgeSystem w L u → ∀ t, bright P.toHodgeSystem w L t) ∧
      ∀ b, H.eval u ∘ b ∈ prism w (glassy P u) L → ∀ v, H.eval v ∘ b ∈ prism w (glassy P v) L := by
  -- Also GeometricPeriods.{GermGeometry.UltralimitPullback,Voyage.Bases}; use OAI.NumberTheory.Transcendence.PeriodSystems prior.
  have : Countable H.A := by
    let W := museum H
    have : Countable W.field := (Module.finBasis ℚ W.field).equivFun.injective.countable
    have := W.smooth
    exact AlgebraicGeometry.Sp.countable_ring W.model.π
  let S := {L : Lag n // DefinedOver ℚ (SetLike.coe L)}
  have : Countable S := count_defined.to_subtype
  let clauses : S ⊕ (S × (n ⊕ n → H.A)) → H.Mark → Prop := Sum.elim
    (fun L => bright P.toHodgeSystem w L.val)
    (fun c v => H.eval v ∘ c.2 ∈ prism w (glassy P v) c.1.val)
  have pc (j) : PropagatesAlongHolomorphicDisks (clauses j) := by
    rcases j with L|⟨L,b⟩
    · exact propagates_polarizingSubspace (stationary h) w L.val
    · exact promotes_mem a w L.val b
  obtain ⟨u,g⟩ := exists_point_of_countable_diskPropagation clauses pc
  exact ⟨u, fun L r => ⟨g (.inl ⟨L,r⟩), fun b => g (.inr (⟨L,r⟩,b))⟩⟩

/-! ## Promotion witness gives stable graph -/

-- This argument including `clear_vector` follows / adapts Geo.Analytic.DiskPropagation;
-- adjust residue base (prime field).
open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma clear_vector {ι : Type} [Fintype ι] {u : H.Mark} {x : ι → ℂ}
    (r : IsRationalPoint (residue u) x) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ b, H.eval u ∘ b = d • x := by
  let s := Set.range (H.eval u)
  let B := Algebra.adjoin ℚ s
  let K := IntermediateField.adjoin ℚ s
  let y (i : ι) : K := ⟨x i, isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp r i)⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) y
  have hb : B ≤ (H.eval u).toRatAlgHom.range := Algebra.adjoin_le (Set.Subset.refl _)
  have lift (i) : ∃ a, H.eval u a = d.val.val * x i := by
    obtain ⟨t,e⟩ := h i
    have e' : t.val = d.val.val * x i := by
      rw [Algebra.smul_def] at e
      exact congrArg (fun t : K => t.val) e
    rw [← e']
    exact hb t.property
  choose b eb using lift
  refine ⟨d.val.val, ?_, b, funext eb⟩
  exact fun z => nonZeroDivisors.ne_zero d.property (Subtype.ext z)

private theorem same_lag (P : Panel p H n) (w : ℤ) (L : Lag n) (u v : H.Mark) (e : H.eval u = H.eval v)
    (d : DefinedOver (residue u) (SetLike.coe (prism w (glassy P u) L)))
    (g : ∀ b, H.eval u ∘ b ∈ prism w (glassy P u) L → H.eval v ∘ b ∈ prism w (glassy P v) L) :
    prism w (glassy P u) L = prism w (glassy P v) L := by
  refine Submodule.eq_of_le_of_finrank_eq (d.le_of_rat ?_)
    ((finrank_glSub ..).trans (finrank_glSub ..).symm)
  intro x hx r
  obtain ⟨c,nz,b,bx⟩ := clear_vector r
  rw [← (prism w (glassy P v) L).smul_mem_iff nz, ← bx]
  rw [e]
  exact g b (bx.symm ▸ (prism w (glassy P u) L).smul_mem c hx)

private def phase (V : HodgeSystem p H n) (s t : H.Mark) (e : H.loc s = H.loc t) :=
  GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift s t e)

private lemma shines [GeometricWeightTheory] (P : Panel p H n) (a : P.Sound) (h : P.Horizontal)
    (g : ∀ x, GeometricSystem (residue x) (arch P x (residue x))) (w : ℤ) :
    ∃ (u : H.Mark) (L : Lag n), (∀ t, bright P.toHodgeSystem w L t) ∧
      ∀ v (e : H.loc u = H.loc v), glSub (dup (phase P.toHodgeSystem u v e) 1) L = L := by
  obtain ⟨u, pr⟩ := promoted a h w
  obtain ⟨L,b,d⟩ := exists_polarizing_subspace_definedOver (X := glassy P u) (g u) w
  obtain ⟨all_,gm⟩ := pr L b.defined
  have M : (glassy P u).HasMHS id (P.fiber u) :=
    ⟨fun _ => rfl, fun _ => definedOver_top _⟩
  rw [M.W_eq] at b
  refine ⟨u,L,all_ b, fun v e => ?_⟩
  have eq := same_lag P w L u v (congrArg Sol.toRingHom e) d (fun b h => gm b h v)
  apply (prism w (glassy P v)).injective
  rw [← eq, prism, ← glSub_mul, ← dup_mul, mul_one]
  have eq' : (glassy P v).P * phase P.toHodgeSystem u v e = (glassy P u).P := by
    change (P.P v)⁻¹ * _ = (P.P u)⁻¹
    rw [P.P_eq u v e, _root_.mul_inv_rev, mul_assoc, phase, inv_mul_cancel, mul_one]
  rw [eq']
  rfl

/-! ## Back to full base -/

private lemma matched (V : HodgeSystem p H n)
    (f : Pass J H) (hf : f.Principal) (r : Set.range f.lift = H.loc ⁻¹' Set.range f.pt)
    (u : J.Mark) (s t : H.Mark) (e : H.loc s = H.loc t) :
    ∃ (v : J.Mark) (d : J.loc u = J.loc v), phase V s t e = phase (V.pull f) u v d := by
  -- Shift at any point occurs already over f(u) ...
  obtain ⟨m,⟨h,hm⟩,-⟩ := H.covering.existsUnique_continuousMap_lifts H.loc s t e.symm
  subst t
  have eq : H.loc (f.lift u) = H.loc (m (f.lift u)) := (congrFun hm _).symm
  -- ... so it occurs in the chart.
  have mem : m (f.lift u) ∈ Set.range f.lift := by
    rw [r]
    exact ⟨J.loc u,(f.loc_lift u).symm.trans eq⟩
  obtain ⟨v,hv⟩ := mem
  rw [← hv, f.loc_lift, f.loc_lift] at eq
  refine ⟨v,hf.pt_injective eq, ?_⟩
  have be : ∀ z, H.loc ((ContinuousMap.id _) z) = H.loc (m z) :=
    fun _ => (congrFun hm _).symm
  unfold phase
  apply congrArg
  refine (V.toArithmeticSystem.shift_eq _ _ be s (f.lift u)).trans ?_
  simp only [← hv]
  rfl

public theorem satin [GeometricWeightTheory] (V : HodgeSystem p H n) (h : V.Horizontal)
    (f : Pass J H) (hf : f.Principal) (r : Set.range f.lift = H.loc ⁻¹' Set.range f.pt)
    (P : Panel p J n) (eq : P.toHodgeSystem = V.pull f) (a : P.Sound)
    (g : ∀ x, GeometricSystem (residue x) (arch P x (residue x))) (w : ℤ) :
    ∃ B, V.GradedPolarization w B := by
  obtain ⟨u,L,b,d⟩ := shines P a (by rw [eq]; exact h.pull f) g w
  rw [eq] at b d
  have all_ : ∀ t, bright V w L t := by
    have op := (f.localHomeo hf.etale).isOpenMap.isOpen_range
    apply PropagatesAlongHolomorphicDisks.of_eventually (propagates_polarizingSubspace (stationary h) w L) (x := f.lift u)
    filter_upwards [op.eventually_mem (Set.mem_range_self u)]
    rintro _ ⟨v,rfl⟩
    exact b v
  obtain ⟨B,bB⟩ := exists_shows (all_ H.zero).defined
  refine ⟨_, isRationalPoint_matrix_iff_range.mpr ⟨B,rfl⟩, fun t => Paint.form (all_ t) bB,
    fun s t e x hx y hy => ?_⟩
  obtain ⟨v,e',match_⟩ := matched V f hf r u s t e
  simpa only [Units.val_one, one_mul] using!
    Paint.compare (all_ s) bB (phase V s t e) 1 (B.map (algebraMap ℚ ℂ))
      (by rw [match_, d v e']; exact bB) hx hy

/-! ## Pure convention -/

open OAI.NumberTheory.Transcendence.MumfordTate.Spec View
open scoped ComplexOrder

public theorem glow {V : HodgeSystem p H n} {w : ℤ} {B} (s : V.GradedPolarization w B)
    (hw : ∀ t, (V.fiber t).W (w-1) = ⊥ ∧ (V.fiber t).W w = ⊤) :
    V.Glow w B := by
  constructor
  · intro t
    have m := (V.fiber t).sys_hasMHS
    have b := s.form t
    rw [(hw t).1, (hw t).2] at b
    refine ⟨m.isMHS, RSys.pureWeight_of_W (m.W_eq ▸ (hw t).1) (m.W_eq ▸ (hw t).2),
      ⟨⟨s.rational, isRationalPoint_top _, fun z => ?_⟩, ?_⟩⟩
    · rw [RSys.lineTwist_T, gl1_line, gl_smul_val, Units.val_zpow_eq_zpow_val, Units.val_mul,
        RSys.dual_T, glDual_val]
      let g := (V.fiber t).sys.T z
      have eq : g.valᵀ * (B * g.val) = (z.1.val * z.2.val)^w • B := by
        apply ext_dot
        intro x y
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
          smul_mulVec, dotProduct_smul]
        exact b.hodge z _ Submodule.mem_top _ Submodule.mem_top
      -- As RSys.pairingRow_isHom.
      rw [Matrix.smul_mul, ← Matrix.mul_smul, ← eq, ← Matrix.mul_assoc, ← transpose_mul,
        Units.mul_inv, transpose_one, Matrix.one_mul]
    · apply posDef_dot
      intro x hx
      rw [← mulVec_mulVec]
      exact b.pos x Submodule.mem_top hx
  · intro u v e
    let g := (V.shift u v e).val.map (algebraMap ℚ ℂ)
    have cg : gᴴ = gᵀ := by ext; simp [g]
    change gᴴ * B * g = _
    apply ext_dot
    intro x y
    rw [cg, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact s.transition u v e _ ((hw u).2.symm ▸ Submodule.mem_top)
      _ ((hw u).2.symm ▸ Submodule.mem_top)

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GradedPolarizationLaws
