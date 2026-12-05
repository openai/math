module
public import OAI.Yamabe.Continuation.CompactnessHypotheses
public import OAI.Yamabe.Continuation.FiniteForcing
public import OAI.Yamabe.Continuation.MaximumBound
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Continuation.UhlenbeckCompactness
import OAI.Yamabe.Continuation.ProbeEvaluation
import OAI.Yamabe.Continuation.ProbeIsometries
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.LaplacianParallel
import OAI.Yamabe.Manifolds.ParameterDomains

namespace OAI

/-!
# Compactness for finitely perturbed monopoles

Implementation of `Yamabe.Continuation.PerturbedEquations.FinitePerturbation.compact`.

## Idea

The perturbations use resolvents (inverses of covariant Helmholtz operators).
So they are nonlocal. To pass to a Uhlenbeck limit we turn the problem into
a *local system* first. The additional fields in that system will be covered
by our compactness theory for augmented monopoles (`OAI.Yamabe.Uhlenbeck.Augmented`). In particular,
a bounded field in that system persists through the limit, through gauge
fixing and through removal of singularities. We need not argue separately here
that resolvents converge on bubbling families.

## Equations

Fix a combined structure B and monopole data q. The finitely perturbed
monopole equation on c=(A,v), written `perturb g q w B c = 0`, is

  (F⁺ - rx(v), Dv) = - ∑ l, w(l) • g(l)(c).

Each source g(l) depends pointwise on the spinor and on auxiliary fields
indexed by finitely many probes s. Bring in the variables for all sources,
including those needed to evaluate the probes (close the finite set under
`IteratedProbe.tail`; see `Covers`). The new unknown y holds all these auxiliary
fields y[s]. We call its canonical value, obtained by evaluating the probes on
a configuration, `values`.

Given *pointwise* (v,y), we can read off local expressions

  f = weighted sum of sources evaluated at (v,y)        (`force`),
  d = (rx(v) - f.fst, v)                                  (`data`),
  r[s] = ε⁻¹ • (y[s] - s.rhs(d, y[s.tail])).

Here ε = s.scale. We take augmentation term (-f,r) (`aug`), so the local system is

  (F⁺ - rx(v), Dv) = - f,
  lap y = r.

These are all clean semilinear couplings. In particular note the trick to
remove the explicit curvature dependence of the source's probes: d is
pointwise order zero, but the main two equations imply d=(F⁺,v), which is the
probe input.

## Equivalence

The auxiliary space `ProbeTuple` is the Hilbert product of the probe fibers with
diagonal representation. Projecting its covariant Laplacian to each
coordinate, and using d=(F⁺,v), the auxiliary equation is precisely the
system of probe Helmholtz equations

  (1 - ε • lap) y[s] = s.rhs((F⁺,v), y[s.tail]).

These uniquely specify y (`IteratedProbe.eval_unique`; dependency order is triangular
since `s.rhs` does not use the tail field in the initial probe case).
Thus smooth solutions of the local system are precisely smooth perturbed
solutions equipped with the canonical iterated probe fields (`solves_iff`).

## Compactness

The local coefficients depend smoothly on the parameters. The sources vanish
when the spinor is large; hence by the maximum principle hypothesis
(`UniformMaximumBound`) we have a uniform spinor bound. Iterated probe fields are uniformly
bounded by their own theory (`IteratedProbe.bdd_eval`).

Take a family (indexed by an ultrafilter) with parameters converging,
structures possibly varying, under the appropriate topological hypotheses on
charges. Gather the parameters over the limit cloud, invoke
`Compactness.solution_compact` on the smooth augmented solutions, and transfer
the limiting solution back to the perturbed problem.
-/

noncomputable section

open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation.PerturbedEquations.FinitePerturbation
open Manifolds Monopole ResolventProbe Uhlenbeck Set

section
variable {X : Type} [TopologicalSpace X] [Space X] [Model X (Rn 4)]
variable {P : Bundle X SO4} {L : Type}

/-- The variables needed by all the probes are accounted for in S. -/
structure Covers (g : L → Source P) (S : Finset (IteratedProbe P)) : Prop where
  seeds : ∀ l, (g l).seeds ⊆ S
  closed : ∀ s ∈ S, s.tail ∈ S

omit [Model X (Rn 4)] in
theorem exists_covers [Fintype L] (g : L → Source P) : ∃ S, Covers g S := by
  classical
  refine ⟨Finset.univ.biUnion (fun l => (g l).seeds.biUnion IteratedProbe.dependencies), ?_, ?_⟩
  · intro l s hs
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨s, hs, s.mem_deps⟩⟩
  · intro s hs
    obtain ⟨l, hl, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_biUnion.mpr ⟨t, ht, IteratedProbe.tail_mem_deps hs⟩⟩

/-- The canonical probe field on a configuration. -/
def values (S : Finset (IteratedProbe P)) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (c : Configuration X) (x : X) :
    ProbeTuple S :=
  ProbeTuple.mk (fun s => s.val.eval q B c x)

theorem values_apply (S : Finset (IteratedProbe P)) (q : Equation X)
    (B : Bundle X SpinGaugeGroup) (c : Configuration X)
    (x : X) (s : S) :
    values S q B c x s = s.val.eval q B c x := ProbeTuple.mk_apply ..

namespace Covers

variable {g : L → Source P} {S : Finset (IteratedProbe P)} (h : Covers g S)

/-- Keep just the coordinates needed by source l. -/
def cut (l : L) (y : ProbeTuple S) : ProbeTuple (g l).seeds :=
  ProbeTuple.mk fun s => y ⟨s, h.seeds l s.property⟩

def tail (s : S) : S := ⟨s.val.tail, h.closed _ s.property⟩

def term (l : L) (x : X) (v : Spinor × ProbeTuple S) : EquationFiber :=
  (g l).finish.f x (v.1, h.cut l v.2)

variable [Fintype L]

/-- Total forcing, given auxiliary field values. -/
def force (w : L → ℝ) (x : X) (v : Spinor × ProbeTuple S) : EquationFiber :=
  ∑ l, w l • h.term l x v

/-- Input to probes. The perturbed monopole equation is used to eliminate
curvature from the RHS of the Laplace equation. -/
def data (q : Equation X) (w : L → ℝ) (x : X) (v : Spinor × ProbeTuple S) : InputFiber :=
  (q.prescription x v.1 - (h.force w x v).1, v.1)

/-- Laplace prescription given probe input and auxiliary field values.
Equivalently, the resolvent Helmholtz equations for all probe variables. -/
def rhs (x : X) (v : InputFiber × ProbeTuple S) : ProbeTuple S :=
  ProbeTuple.mk fun s => s.val.scale⁻¹ • (v.2 s - s.val.rhs x (v.1, v.2 (h.tail s)))

def aug (q : Equation X) (w : L → ℝ) : AugmentedEquation X (ProbeTuple S) where
  toEquation := q
  add x v := (-h.force w x v, h.rhs x (h.data q w x v, v.2))

/-- Joint augmented equation over parameter family; restricts by definition to `aug`. -/
def pack {K : Type} [TopologicalSpace K] (q : Param K → Equation X) (w : Param K → L → ℝ) :
    AugmentedEquation (Param K × X) (ProbeTuple S) where
  toEquation := Equation.pack q
  add z := (h.aug (q z.1) (w z.1)).add z.2

/-! ### Raw identities -/

def Main (q : Equation X) (w : L → ℝ) (B : Bundle X SpinGaugeGroup) (c : Configuration X)
    (y : X → ProbeTuple S) : Prop :=
  ∀ x, q.operator B c x = -h.force w x (c.v x, y x)

def Auxiliary (q : Equation X) (B : Bundle X SpinGaugeGroup) (c : Configuration X)
    (y : X → ProbeTuple S) : Prop :=
  ∀ x, (B.push (manyRep S)).laplacian q.metric (Connection.push (manyRep S) (q.conn c.A)) y x =
    h.rhs x (input q B c x, y x)

theorem perturb_iff (q : Equation X) (w : L → ℝ) (B : Bundle X SpinGaugeGroup) (c : Configuration X) :
    perturb g q w B c = 0 ↔ h.Main q w B c (values S q B c) := by
  rw [funext_iff, Main]
  refine forall_congr' fun x => ?_
  simp only [perturb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    add_eq_zero_iff_eq_neg]
  simp only [force, term, cut, values_apply, Source.eval]

theorem data_eq_input {q : Equation X} {w : L → ℝ} {B : Bundle X SpinGaugeGroup} {c : Configuration X}
    {y : X → ProbeTuple S} (hm : h.Main q w B c y) (x : X) :
    h.data q w x (c.v x, y x) = input q B c x := by
  have hx := congrArg Prod.fst (hm x)
  change q.Fplus B c.A x - q.prescription x (c.v x) = -(h.force w x (c.v x, y x)).1 at hx
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at hx
  exact Prod.ext hx.symm rfl

theorem res_zero_iff (q : Equation X) (w : L → ℝ) (B : Bundle X SpinGaugeGroup) (c : Configuration X)
    (y : X → ProbeTuple S) :
    (∀ x, (h.aug q w).res B (manyRep S) c y x = 0) ↔
      h.Main q w B c y ∧ h.Auxiliary q B c y := by
  simp only [AugmentedEquation.res, aug, sub_eq_zero, Prod.mk.injEq, forall_and]
  exact and_congr_right fun hm => forall_congr' fun x => by rw [h.data_eq_input hm x]

/-! ### Validity of coefficients -/

omit [Model X (Rn 4)] [Fintype L] in
theorem term_good (l : L) :
    Prescription.SmoothEquivariantOn P (finishRep S) SpinGaugeGroup.out (h.term l) univ := by
  have hcut : Prescription.SmoothEquivariantOn P (manyRep S) (manyRep (g l).seeds) (fun _ => h.cut l) univ := by
    refine goodOn_many.mpr fun s => ?_
    simp only [cut, ProbeTuple.mk_apply]
    exact (goodOn_many.mp Prescription.SmoothEquivariantOn.id) _
  exact (g l).finish.regular_output.post (Prescription.SmoothEquivariantOn.fst.prodMk (hcut.post Prescription.SmoothEquivariantOn.snd))

omit [Model X (Rn 4)] [Fintype L] in
theorem rhs_good :
    Prescription.SmoothEquivariantOn P (inRep.prodGL (manyRep S)) (manyRep S) h.rhs univ := by
  have hp (s : S) :
      Prescription.SmoothEquivariantOn P (inRep.prodGL (manyRep S)) uRep (fun _ v => v.2 s) univ :=
    goodOn_many.mp Prescription.SmoothEquivariantOn.snd s
  refine goodOn_many.mpr fun s => ?_
  simp only [rhs, ProbeTuple.mk_apply]
  exact ((hp s).sub (s.val.rhs_good.post (Prescription.SmoothEquivariantOn.fst.prodMk (hp (h.tail s))))).smul smoothOn_const

theorem pack_good {K : Type} [TopologicalSpace K]
    {q : Param K → Equation X} {w : Param K → L → ℝ}
    (hq : (Equation.pack q).RegularBackground (P.pull Prod.snd))
    (hw : Smooth ⊤ w) :
    (h.pack q w).RegularBackground (P.pull Prod.snd) (manyRep S) := by
  have hf : Prescription.SmoothEquivariantOn (P.pull (Prod.snd : Param K × X → X)) (finishRep S) SpinGaugeGroup.out
      (fun p => h.force (w p.1) p.2) univ := by
    classical
    unfold force
    induction (Finset.univ : Finset L) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Prescription.SmoothEquivariantOn.zero
    | @insert l t hl ih =>
      simp only [Finset.sum_insert hl]
      exact (((h.term_good l).comp smoothOn_snd (mapsTo_univ ..)).smul
        ((hw.comp smooth_fst).apply l).smoothOn).add ih
  have hd : Prescription.SmoothEquivariantOn (P.pull (Prod.snd : Param K × X → X)) (finishRep S) inRep
      (fun p => h.data (q p.1) (w p.1) p.2) univ :=
    ((hq.prescription.post Prescription.SmoothEquivariantOn.fst).sub (Prescription.SmoothEquivariantOn.fst.post hf)).prodMk Prescription.SmoothEquivariantOn.fst
  exact ⟨hq, hf.neg.prodMk
    ((h.rhs_good.comp smoothOn_snd (mapsTo_univ ..)).post (hd.prodMk Prescription.SmoothEquivariantOn.snd))⟩

end Covers

end

/-! ### Equivalence of systems -/

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]

section
variable {P : Bundle X SO4} {L : Type} [Fintype L]
  {g : L → Source P} {S : Finset (IteratedProbe P)}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] [ConnectedSpace X] in
private theorem config_one {B : Bundle X SpinGaugeGroup} {c : Configuration X}
    (hc : B.SmoothConfig ⊤ c) :
    B.SmoothConfig 1 c :=
  .mk (hc.A.of_le le_top) (hc.v.of_le le_top)

namespace Covers
variable (h : Covers g S)

section
variable {q : Equation X} {w : L → ℝ} {B : Bundle X SpinGaugeGroup} {c : Configuration X} {y : X → ProbeTuple S}
variable (hq : q.RegularBackground P) (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hc : B.SmoothConfig ⊤ c)
include hq hB hr hc

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] [ConnectedSpace X] in
theorem lap_apply
    (hy : (B.push (manyRep S)).SmoothSection ⊤ y) (x : X) (s : S) :
    (B.push (manyRep S)).laplacian q.metric (Connection.push (manyRep S) (q.conn c.A)) y x s =
      (uBundle B).laplacian q.metric (uConn q c) (fun z => y z s) x := by
  have ha : B.rotationBundle.SmoothConnection ⊤ q.rotationConnection := by rw [hr]; exact fun x => hq.alpha x (mem_univ x)
  have hb : B.SmoothConnection ⊤ (q.conn c.A) :=
    (Bundle.smoothConnection_joinConn_iff (hB.of_le le_top)).mpr ⟨ha, hc.A⟩
  have he (k : SpinGaugeGroup) (v : ProbeTuple S) : ProbeTuple.proj s (manyRep S k v) = uRep k (ProbeTuple.proj s v) := by
    simp only [ProbeTuple.proj_apply, manyRep_apply]
  have hnat :
      (uBundle B).laplacian q.metric (uConn q c) (ProbeTuple.proj s ∘ y) x =
        ProbeTuple.proj s ((B.push (manyRep S)).laplacian q.metric
          (Connection.push (manyRep S) (q.conn c.A)) y x) := by
    exact Bundle.laplacian_intertwine
      (hB.of_le (show (2 : ℕ∞) ≤ ⊤ from le_top) x)
      (hb.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top) x)
      he (hy.of_le (show (2 : ℕ∞) ≤ ⊤ from le_top) x)
  simpa only [Function.comp_def, ProbeTuple.proj_apply] using hnat.symm

omit [Fintype L] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] [ConnectedSpace X] in
theorem auxiliary_iff
    (hy : (B.push (manyRep S)).SmoothSection ⊤ y) :
    h.Auxiliary q B c y ↔
      ∀ s : S, Helmholtz (uBundle B) q.metric (uConn q c) s.val.scale (fun x => y x s) =
        fun x => s.val.rhs x (input q B c x, y x (h.tail s)) := by
  have ext (a b : ProbeTuple S) : a = b ↔ ∀ s : S, a s = b s := ⟨by rintro rfl; exact fun _ => rfl, ProbeTuple.ext⟩
  simp only [Auxiliary, ext, funext_iff, rhs, ProbeTuple.mk_apply, Helmholtz, Pi.sub_apply, Pi.smul_apply]
  rw [forall_comm]
  refine forall_congr' fun s => forall_congr' fun x => ?_
  rw [lap_apply hq hB hr hc hy x s, eq_inv_smul_iff₀ s.val.eps_pos.ne', eq_comm,
    sub_eq_iff_eq_add, sub_eq_iff_eq_add']

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem values_smoothSection :
    (B.push (manyRep S)).SmoothSection ⊤ (values S q B c) := by
  rw [smoothSection_many]
  intro s
  simp only [values_apply]
  exact s.val.smoothSection_eval hB hr hq hc

omit [Fintype L] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem auxiliary_values :
    h.Auxiliary q B c (values S q B c) := by
  rw [h.auxiliary_iff hq hB hr hc (values_smoothSection hq hB hr hc)]
  intro s
  simp only [values_apply]
  exact s.val.helm_eval_smooth hB hr hq hc

omit [Fintype L] [ConnectedSpace X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem eq_values
    (hy : (B.push (manyRep S)).SmoothSection ⊤ y)
    (ha : h.Auxiliary q B c y) :
    y = values S q B c := by
  rw [h.auxiliary_iff hq hB hr hc hy] at ha
  have hh := IteratedProbe.eval_unique hB hr hq (config_one hc) S h.closed
    (fun s z => y z s) (smoothSection_many.mp (hy.of_le le_top)) ha
  funext x
  refine ProbeTuple.ext fun s => ?_
  rw [values_apply]
  exact congrFun (hh s) x

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Smooth solutions of the augmented system are perturbed monopoles equipped
with the canonical tuple of probe values. -/
theorem solves_iff :
    (h.aug q w).Solves B (manyRep S) c y univ ↔
      perturb g q w B c = 0 ∧ y = values S q B c := by
  rw [h.perturb_iff]
  constructor
  · intro hs
    have hy : (B.push (manyRep S)).SmoothSection ⊤ y := fun x => hs.aux x (mem_univ x)
    obtain ⟨hm, ha⟩ := (h.res_zero_iff ..).mp fun x => hs.zero x (mem_univ x)
    obtain rfl := h.eq_values hq hB hr hc hy ha
    exact ⟨hm, rfl⟩
  · rintro ⟨hm, rfl⟩
    refine ⟨fun x _ => hB x, fun x _ => hc x,
      fun x _ => values_smoothSection hq hB hr hc x, ?_⟩
    exact fun x _ => (h.res_zero_iff ..).mpr ⟨hm, h.auxiliary_values hq hB hr hc⟩ x

end

end Covers

/-! ### Uniform bounds -/

open Filter Topology

omit [ConnectedSpace X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
/-- The value bound for each individual probe implies a bound on the tuple. -/
theorem values_bound (S : Finset (IteratedProbe P)) :
    ∃ C : ℝ, ∀ (q : Equation X) (B : Bundle X SpinGaugeGroup) (c : Configuration X),
      q.RegularBackground P → B.Regular ⊤ → B.rotationBundle = P → B.SmoothConfig ⊤ c →
      ∀ x : X, ‖values S q B c x‖ ≤ C := by
  choose C hC using fun s : S => s.val.bdd_eval
  refine ⟨Real.sqrt (∑ s : S, (C s)^2), ?_⟩
  intro q B c hq hB hr hc x
  apply Real.le_sqrt_of_sq_le
  rw [ProbeTuple.norm_sq]
  exact Finset.sum_le_sum fun s _ => by
    rw [values_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC s B q c hB hr hq (config_one hc) x) 2

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] in
/-- At large spinor all the sources vanish and the unperturbed equation applies. -/
theorem spinor_bound {q : ℝ → Equation X} (hm : UniformMaximumBound P q) (g : L → Source P) :
    ∃ C : ℝ, ∀ (t : ℝ) (w : L → ℝ) (B : Bundle X SpinGaugeGroup) (c : Configuration X),
      B.Regular ⊤ → B.rotationBundle = P → B.SmoothConfig ⊤ c → perturb g (q t) w B c = 0 →
      ∀ x : X, ‖c.v x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hm
  choose M hM using fun l => (g l).finish.large
  obtain ⟨D, hD⟩ := (finite_range M).bddAbove
  refine ⟨max C D, ?_⟩
  intro t w B c hB hr hc hs x
  have hv : Continuous (fun y => ‖c.v y‖) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let f z := (SpinGaugeGroup.pos (B.frame y z)).symm (c.v z)
    have hf : SmoothAt ⊤ f y := hc.v y
    have e (z) : ‖f z‖ = ‖c.v z‖ := by
      rw [← SpinGaugeGroup.norm_pos (B.frame y z) (f z)]
      simp only [f, ContinuousLinearEquiv.apply_symm_apply]
    simpa only [e] using hf.continuousAt.norm
  obtain ⟨y, -, hy'⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuousOn
  have hy (z : X) : ‖c.v z‖ ≤ ‖c.v y‖ := hy' (mem_univ _)
  refine (hy x).trans ?_
  rcases le_or_gt ‖c.v y‖ D with h | h
  · exact le_max_of_le_right h
  apply le_max_of_le_left
  refine hC t B c hB hr hc y ?_ (Eventually.of_forall hy)
  filter_upwards [hv.continuousAt.eventually (lt_mem_nhds h)] with z hz
  have hz₀ (l) : (g l).eval (q t) B c z = 0 :=
    hM l z _ (lt_of_le_of_lt (hD (mem_range_self l)) hz)
  simpa only [perturb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    hz₀, smul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply] using congrFun hs z

end

open Clutching Compactness Filter Topology

/-! ### Compactness -/

public theorem compact_aux {I L : Type} [Fintype L] {l : Ultrafilter I}
    {P : Bundle X SO4} {o : Orientation X} {Canonical : Bundle X SpinGaugeGroup → Prop}
    (h : ChargeHypotheses P o Canonical)
    {q : ℝ → Equation X}
    (hq : Equation.RegularFamily P q)
    (hor : ∀ t, (q t).solderForm.orient = o)
    (hm : UniformMaximumBound P q)
    {g : L → Source P}
    {t : I → ℝ} {w : I → L → ℝ} {t₀ : ℝ} {w₀ : L → ℝ}
    (ht : Tendsto t l (𝓝 t₀)) (hw : Tendsto w l (𝓝 w₀))
    {B : I → Bundle X SpinGaugeGroup}
    (hB : ∀ i, (B i).Regular ⊤)
    (hrot : ∀ i, (B i).rotationBundle = P)
    (hk : ∀ i, charge o (B i).adjointGaugeBundle ≤ target)
    {z : I → Configuration X}
    (hz : ∀ i, (B i).SmoothConfig ⊤ (z i))
    (hs : ∀ i, perturb g (q (t i)) (w i) (B i) (z i) = 0) :
    ∃ (B₀ : Bundle X SpinGaugeGroup) (z₀ : Configuration X),
      Canonical B₀ ∧ B₀.Regular ⊤ ∧ B₀.rotationBundle = P ∧ charge o B₀.adjointGaugeBundle ≤ target ∧
      B₀.SmoothConfig ⊤ z₀ ∧ perturb g (q t₀) w₀ B₀ z₀ = 0 ∧
      ChargeDrop l o B z B₀ z₀ := by
  obtain ⟨S, hcover⟩ := exists_covers g

  -- Pack the augmented family over the cloud.
  let tc : FilterLimit l.toFilter → ℝ := FilterLimit.extend t t₀
  let wc : FilterLimit l.toFilter → L → ℝ := FilterLimit.extend w w₀
  let Q : AugmentedEquation (FilterLimit l.toFilter × X) (ProbeTuple S) := hcover.pack (K := FilterLimit.Base l.toFilter) (q ∘ tc) wc
  have hQ : Q.RegularBackground (P.pull Prod.snd) (manyRep S) := by
    have htc : Smooth ⊤ tc := smooth_from_param (FilterLimit.continuous_extend.mpr ht)
    exact hcover.pack_good ((Equation.regularBackground_pack_iff h.regular_bundle).mpr (hq.comp htc h.regular_bundle))
      (smooth_from_param (FilterLimit.continuous_extend.mpr hw))
  have hQor (p : FilterLimit l.toFilter) : (Q.slice p).solderForm.orient = o := hor (tc p)
  have hqt (a : ℝ) : (q a).RegularBackground P := hq.apply a h.regular_bundle

  -- Every input solution lifts, and we have the uniform bounds.
  let y (i : I) := values S (q (t i)) (B i) (z i)
  have hsol (i : I) : (Q.slice (.at i)).Solves (B i) (manyRep S) (z i) (y i) univ := by
    change (hcover.aug (q (t i)) (w i)).Solves _ _ _ _ _
    exact (hcover.solves_iff (hqt _) (hB i) (hrot i) (hz i)).mpr ⟨hs i, rfl⟩
  obtain ⟨C, hC⟩ := spinor_bound hm g
  obtain ⟨D, hD⟩ := values_bound S
  have hbd (i : I) (x : X) : ‖(z i).v x‖ ≤ max C D ∧ ‖y i x‖ ≤ max C D :=
    ⟨le_max_of_le_left (hC _ _ _ _ (hB i) (hrot i) (hz i) (hs i) x),
     le_max_of_le_right (hD _ _ _ (hqt _) (hB i) (hrot i) (hz i) x)⟩

  obtain ⟨B₀, z₀, y₀, hca, hr, hk₀, hs₀, hd⟩ :=
    solution_compact h norm_manyRep hQ hQor hrot hk hsol hbd
  have hB₀ : B₀.Regular ⊤ := fun x => hs₀.b x (mem_univ x)
  have hz₀ : B₀.SmoothConfig ⊤ z₀ := fun x => hs₀.conf x (mem_univ x)
  refine ⟨B₀, z₀, hca, hB₀, hr, hk₀, hz₀, ?_, hd⟩
  change (hcover.aug (q t₀) w₀).Solves _ _ _ _ _ at hs₀
  exact ((hcover.solves_iff (hqt _) hB₀ hr hz₀).mp hs₀).1

end Yamabe.Continuation.PerturbedEquations.FinitePerturbation

end
end OAI

namespace OAI

/-!
# Uhlenbeck compactness for the perturbed monopole problem

Proof via conversion to the augmented equations.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation.PerturbedEquations.FinitePerturbation
open Manifolds Monopole Clutching ResolventProbe Compactness Filter Topology

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]

/-- Compactness with charge drop for smooth monopoles perturbed by probe sources. -/
theorem compact {I L : Type} [Fintype L] {l : Ultrafilter I}
    {P : Bundle X SO4} {o : Orientation X} {Canonical : Bundle X SpinGaugeGroup → Prop}
    (h : ChargeHypotheses P o Canonical)
    {q : ℝ → Equation X}
    (hq : Equation.RegularFamily P q)
    (hor : ∀ t, (q t).solderForm.orient = o)
    (hm : UniformMaximumBound P q)
    {g : L → Source P}
    {t : I → ℝ} {w : I → L → ℝ} {t₀ : ℝ} {w₀ : L → ℝ}
    (ht : Tendsto t l (𝓝 t₀)) (hw : Tendsto w l (𝓝 w₀))
    {B : I → Bundle X SpinGaugeGroup}
    (hB : ∀ i, (B i).Regular ⊤)
    (hrot : ∀ i, (B i).rotationBundle = P)
    (hk : ∀ i, charge o (B i).adjointGaugeBundle ≤ target)
    {z : I → Configuration X}
    (hz : ∀ i, (B i).SmoothConfig ⊤ (z i))
    (hs : ∀ i, perturb g (q (t i)) (w i) (B i) (z i) = 0) :
    ∃ (B₀ : Bundle X SpinGaugeGroup) (z₀ : Configuration X),
      Canonical B₀ ∧ B₀.Regular ⊤ ∧ B₀.rotationBundle = P ∧ charge o B₀.adjointGaugeBundle ≤ target ∧
      B₀.SmoothConfig ⊤ z₀ ∧ perturb g (q t₀) w₀ B₀ z₀ = 0 ∧
      ChargeDrop l o B z B₀ z₀ :=
  compact_aux h hq hor hm ht hw hB hrot hk hz hs

end Yamabe.Continuation.PerturbedEquations.FinitePerturbation

end

end OAI
