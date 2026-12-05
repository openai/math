module

public import OAI.Yamabe.TorusCap.EulerComparisonPair
public import OAI.Yamabe.TorusCap.EulerProblem
public import OAI.Yamabe.TorusCap.EulerComparisonPartial
public import OAI.Yamabe.Degree.AbsoluteCount
public import OAI.Yamabe.Degree.Transfer
import OAI.Yamabe.Manifolds.BundleLinearEquivTopology
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.SignedDegree
import OAI.Yamabe.Degree.FamilyContinuity
import OAI.Yamabe.Degree.Naturality

namespace OAI

/-!
# Orientation and degree transport

Lifting the pointwise linear comparison to gauge problems, and
a degree law in the vertically transverse case.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Yamabe.TorusCap.EulerDegree

open Yamabe.Gauge Yamabe.Degree Yamabe.Manifolds

section

/-!
## Rotation lemma for finite-dimensional flags
-/

open scoped unitInterval

variable {G H V : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : H →L[ℝ] G} {p : G →L[ℝ] V}

/-- Changing coordinates on the quotient preserves split exactness. -/
theorem split_post (h : SplitQuot i p) (u : V ≃L[ℝ] V) :
    SplitQuot i (u.toContinuousLinearMap ∘L p) where
  left := h.left
  exact x := (map_eq_zero_iff _ u.injective).trans (h.exact x)
  surjective := u.surjective.comp h.surjective

/-- Suppose g acts on quotient V via w, orientation compatible
with v; and u is orientation preserving. Then we can rotate p
so as to intertwine with v u. -/
theorem rotate_twist [FiniteDimensional ℝ V] (h : SplitQuot i p)
    {u v w : V ≃L[ℝ] V} (hu : Joined 1 u) (hv : Joined v w)
    {g : G ≃L[ℝ] G} (hw : ∀ ξ, p (g ξ) = w (p ξ)) :
    ∃ q, Rotate i p q ∧ ∀ ξ, q (g ξ) = v (u (p ξ)) := by
  obtain ⟨a⟩ := hu
  obtain ⟨b⟩ := hv.symm
  let r := w.symm.toContinuousLinearMap ∘L p
  let qq (t : I) := (b t).toContinuousLinearMap ∘L ((a t).toContinuousLinearMap ∘L r)
  have c : Continuous qq :=
    (continuous_cle_coe.comp b.continuous).clm_comp
      ((continuous_cle_coe.comp a.continuous).clm_comp continuous_const)
  have qq0 : qq 0 = p := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    change b 0 (a 0 (w.symm (p ξ))) = p ξ
    rw [a.source, b.source]
    exact w.apply_symm_apply _
  refine ⟨qq 1, ⟨⟨⟨qq, c⟩, qq0, rfl⟩, ?_⟩, ?_⟩
  · intro t
    exact ⟨split_post (split_post (split_post h w.symm) (a t)) (b t), CompactOperator.finite⟩
  · intro ξ
    change b 1 (a 1 (w.symm (p (g ξ)))) = _
    rw [hw, w.symm_apply_apply, a.target, b.target]

end

variable {G H X Y V : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {η : H →G G} {p : Lie G →L[ℝ] V}
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {σ : SmoothRepresentation H V}
    {f : X → Y} {r : X → V} {o : OrientationField a f}
    {S T : Set X} {i : ℤ} {N : ℕ}

section

/-!
## Added rows
-/

abbrev stack (f : X → Y) (r : X → V) : X → Y × V :=
  fun x => (f x, r x)

abbrev target (η : H →G G) (b : SmoothRepresentation G Y) (σ : SmoothRepresentation H V) :
    SmoothRepresentation H (Y × V) :=
  (b.pull η).prod σ

/-- Vertical derivative. -/
def vert (a : AffineAction G X) (r : X → V) (x : X) : Lie G →L[ℝ] V :=
  fderiv ℝ r x ∘L a.velocity x

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace
    Y] [NormedSpace ℝ V] [CompleteSpace V] in
theorem stack_zero {x : X} :
    stack f r x = 0 ↔ f x = 0 ∧ r x = 0 :=
  ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩

/-- Smooth equivariant added row. -/
structure Row (η : H →G G) (a : AffineAction G X) (σ : SmoothRepresentation H V) (r : X → V) :
    Prop where
  equivariant : Equivariant (a.pull η) σ r
  smooth : ContDiff ℝ ∞ r

/-- Added row implementing a gauge change.
Its vertical derivative equals p modulo compact operators, so gives
an admissible gauge condition after supplementing by H-gauge conditions.
The intertwining condition on p ensures orientation compatibility. -/
structure GaugeFixing (η : H →G G) (p : Lie G →L[ℝ] V)
    (a : AffineAction G X) (σ : SmoothRepresentation H V) (r : X → V) : Prop extends Row η a σ r where
  regular_pull_of_regular : a.Regular → (a.pull η).Regular
  rep_compactDerivative : σ.CompactDerivative
  split : SplitQuot η.dLie p
  res (x : X) : CompactOperator (vert a r x - p)
  intertwine (h : H) :
    ∃ q, Rotate η.dLie p q ∧
      ∀ ξ : Lie G, q (Lie.Ad G (η h) ξ) = σ.lin h (p ξ)

omit [CompleteSpace X] [CompleteSpace V] in
theorem partial_fix (d : PartialFixing η p a σ r) :
    GaugeFixing η p a σ r where
  equivariant := d.equiv
  smooth := d.sm
  regular_pull_of_regular _ := d.good
  rep_compactDerivative := d.target
  split := d.split
  res := d.compact
  intertwine h := ⟨p, .refl d.split, d.intertwine h⟩

namespace Row

variable (d : Row η a σ r)
include d

omit [LieGroup G] [LieGroup H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem equivariant_stack (he : Equivariant a b f) :
    Equivariant (a.pull η) (target η b σ) (stack f r) :=
  fun h x => Prod.ext (he (η h) x) (d.equivariant h x)

omit [LieGroup G] [LieGroup H] [CompleteSpace X] [CompleteSpace V] in
theorem slide_row {r' : X → V} (d' : Row η a σ r') (t : ℝ) :
    Row η a σ (fun x => slide (r x) (r' x) t) where
  equivariant h x := by
    change slide (r _) (r' _) _ = _
    rw [d.equivariant, d'.equivariant]
    exact (map_slide (σ.lin h).toContinuousLinearMap _ _ _).symm
  smooth := (contDiff_const.smul d.smooth).add (contDiff_const.smul d'.smooth)

omit [LieGroup G] [LieGroup H] [CompleteSpace X] [CompleteSpace V] in
theorem smooth_slide {r' : X → V} (d' : Row η a σ r') :
    ContDiff ℝ ∞ (fun z : ℝ × X => slide (r z.2) (r' z.2) z.1) :=
  ((contDiff_const.sub contDiff_fst).smul (d.smooth.comp contDiff_snd)).add
    (contDiff_fst.smul (d'.smooth.comp contDiff_snd))

end Row

end

section

/-!
## Changing gauges in raw problems

The row change acts pointwise on linearizations and orientations; it
preserves indices and intertwines all orientation actions by H. This
lifts globally good problems, and valid problems on any upstairs island
lying over a downstairs island (also in families).
-/

/-- Transport orientations to the stacked problem. -/
def liftMarking (η : H →G G) (p : Lie G →L[ℝ] V) (r : X → V)
    (o : OrientationField a f) : OrientationField (a.pull η) (stack f r) :=
  fun x => swap η.dLie p _ _ (o x)

variable {x : X}

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem Row.linear (d : Row η a σ r) (hl : DifferentiableAt ℝ f x)
    (v : X) :
    (linearization (a.pull η) (stack f r) x).D v =
      (fderiv ℝ f x v, fderiv ℝ r x v) :=
  DFunLike.congr_fun
    (hl.hasFDerivAt.prodMk ((d.smooth.differentiable (by simp) x).hasFDerivAt)).fderiv v

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem Row.extra_velocity (d : Row η a σ r) (hl : DifferentiableAt ℝ f x) :
    extra (linearization (a.pull η) (stack f r) x) ∘L (linearization a f x).L =
      vert a r x :=
  ContinuousLinearMap.ext fun ξ => congrArg Prod.snd (d.linear hl (a.velocity x ξ))

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
private theorem diff_act (he : Equivariant a b f)
    (hl : DifferentiableAt ℝ f x) (g : G) :
    DifferentiableAt ℝ f (a.act g x) := by
  have eq : f = fun y => b.lin g (f (a.act g⁻¹ y)) := by
    funext y
    rw [← he g, a.act_inv_act]
  have hl' : DifferentiableAt ℝ f (a.act g⁻¹ (a.act g x)) := by
    rwa [a.inv_act_act]
  have hd := (a.hasFDerivAt_act g⁻¹ (a.act g x)).differentiableAt
  rw [eq]
  exact (b.lin g).differentiableAt.comp _ (hl'.comp _ hd)

namespace GaugeFixing

variable (d : GaugeFixing η p a σ r)
include d

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem change_pair (hl : DifferentiableAt ℝ f x) (hp : (linearization a f x).IsFredholm) :
    Change η.dLie p (linearization a f x) (linearization (a.pull η) (stack f r) x) where
  good := hp
  split := d.split
  gauge ξ := DFunLike.congr_fun (a.pull_velocity η x) ξ
  fst v := congrArg Prod.fst (d.linear hl v)
  residue := by rw [d.extra_velocity hl]; exact d.res x

theorem respects_iff (he : Equivariant a b f) (hl : DifferentiableAt ℝ f x)
    (hp : (linearization a f x).IsFredholm) (h : H) :
    InvariantOrientation (a.pull η) (target η b σ) (stack f r) (liftMarking η p r o) x h ↔
      InvariantOrientation a b f o x (η h) := by
  have down := he.iso (η h) x
  have c := d.change_pair hl hp
  have c' := d.change_pair (diff_act he hl (η h)) (down.fredholm hp)
  have eq := c.natural_rotate c' down ((d.equivariant_stack he).iso h x)
    (η.dLie_Ad h) (d.intertwine h) (o x)
  exact (eq_iff_eq_cancel_right.mpr eq).trans (Fredholm.SignEquiv.apply_injective _)

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem change_global (hf : FredholmEquation a b f i) (x : X) :
    Change η.dLie p (linearization a f x) (linearization (a.pull η) (stack f r) x) :=
  d.change_pair (hf.sm.differentiable (by simp) x) (hf.fredholm x)

theorem liftGlobal (hf : FredholmEquation a b f i) :
    FredholmEquation (a.pull η) (target η b σ) (stack f r) i where
  aGood := d.regular_pull_of_regular hf.aGood
  bGood := (hf.bGood.pull η).prod d.rep_compactDerivative
  equiv := d.equivariant_stack hf.equiv
  sm := hf.sm.prodMk d.smooth
  fredholm x := (d.change_global hf x).isFredholm_lift
  index x := (d.change_global hf x).index.trans (hf.index x)

theorem continuousMarking (hf : FredholmEquation a b f i) (ho : ContinuousOrientation a f o) :
    ContinuousOrientation (a.pull η) (stack f r) (liftMarking η p r o) :=
  fun x => (d.change_global hf x).plim_swap tendsto_const_nhds (ho x)
    (continuousAt_linearization _ (d.liftGlobal hf).sm.contDiffAt)
    (Eventually.of_forall (d.change_global hf))

theorem positive_iff (hf : FredholmEquation a b f i) (h : H) :
    PreservesOrientation (a.pull η) (target η b σ) (stack f r) h ↔ PreservesOrientation a b f (η h) := by
  obtain ⟨o, ho⟩ := hf.exists_orient
  rw [(d.liftGlobal hf).positive_iff (d.continuousMarking hf ho) 0,
    hf.positive_iff ho 0]
  exact d.respects_iff hf.equiv (hf.sm.differentiable (by simp) _) (hf.fredholm _) _

theorem orientable_iff (hf : FredholmEquation a b f i)
    (gen : ∀ g, ∃ h, η h ∈ connectedComponent g) :
    Orientable (a.pull η) (target η b σ) (stack f r) ↔ Orientable a b f := by
  constructor
  · intro ho g
    obtain ⟨h, hh⟩ := gen g
    exact (hf.positive_locallyConstant.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hh mem_connectedComponent).mp
      ((d.positive_iff hf h).mp (ho h))
  · exact fun ho h => (d.positive_iff hf h).mpr (ho _)

end GaugeFixing

/-! ### Families and validity -/

section

variable {F : ℝ → X → Y} {R : ℝ → X → V} {O : ∀ t, OrientationField a (F t)}
    {L L' : ℝ → Set X} {t : ℝ}

-- Transfer soundness family-wise: lifted orientation is continuous
-- by continuity of the downstairs orientation and of the comparison
-- for changes of pairs.
private theorem liftSound
    (d : ∀ u, GaugeFixing η p a σ (R u))
    (sm : ContDiff ℝ ∞ (Function.uncurry R))
    (he : Equivariant a b (F t))
    (hs : ∀ᶠ w in 𝓝 (t, x), FamilyDataAt a b F O i w.1 w.2) :
    FamilyDataAt (a.pull η) (target η b σ) (fun u => stack (F u) (R u))
      (fun u => liftMarking η p (R u) (O u)) i t x := by
  have h := hs.self_of_nhds
  have hl := h.familyC.differentiableAt
  have c := (d t).change_pair hl h.fredholm
  have hF : SmoothFamilyNear F t x := hs.mono fun _ hz => hz.familyC
  have hFR := (hF.prodMk (.of_contDiff sm)).point
  exact
    { familyC := hFR
      fredholm := c.isFredholm_lift
      index := c.index.trans h.index
      respects := fun j => ((d t).respects_iff he hl h.fredholm j).mpr (h.respects _)
      plim := c.plim_swap tendsto_const_nhds h.plim
        (hFR.continuousAt_linearization (a.pull η))
        (hs.mono fun z hz => (d z.1).change_pair hz.familyC.differentiableAt hz.fredholm) }

theorem liftFamily
    (d : ∀ u, GaugeFixing η p a σ (R u))
    (sm : ContDiff ℝ ∞ (Function.uncurry R))
    (hf : OrientedFamilyAt a b F L O t)
    (he : ∀ᶠ u in 𝓝 t, Equivariant a b (F u))
    (up : IsolatedFamilyAt (a.pull η) (fun u => stack (F u) (R u)) L' t)
    (sub : L' t ⊆ L t) :
    OrientedFamilyAt (a.pull η) (target η b σ) (fun u => stack (F u) (R u)) L'
      (fun u => liftMarking η p (R u) (O u)) t where
  toIsolatedFamilyAt := up
  aGood := (d t).regular_pull_of_regular hf.aGood
  bGood := (hf.bGood.pull η).prod (d t).rep_compactDerivative
  equiv := (d t).equivariant_stack hf.equiv
  sound x hx :=
    (((continuous_fst.tendsto (t, x)).eventually he).and
      ((hf.sound x (sub hx)).eventually_nhds)).mono
        fun _ h => liftSound d sm h.1 h.2

end

theorem GaugeFixing.liftValid (d : GaugeFixing η p a σ r)
    (hf : OrientedEquation a b f S o)
    (up : IsolatedLocus (a.pull η) (stack f r) T) (sub : T ⊆ S) :
    OrientedEquation (a.pull η) (target η b σ) (stack f r) T (liftMarking η p r o) :=
  (liftFamily (R := fun _ => r) (fun _ => d) (d.smooth.comp contDiff_snd)
    (hf.const 0) (Eventually.of_forall fun _ => hf.equiv)
    (up.const 0) sub).valid

/-! ### Finite-dimensional flag case -/

variable [FiniteDimensional ℝ V]

omit [CompleteSpace X] [CompleteSpace V] [FiniteDimensional ℝ V] in
private theorem pull_good (e : FlagSplit η V) (ha : a.Regular) : (a.pull η).Regular := by
  obtain ⟨C, hC⟩ := e.split.left
  exact ha.pull η e.embed ⟨C, ContinuousLinearMap.ext hC⟩

omit [CompleteSpace X] [CompleteSpace V] in
theorem flag_fix (e : EulerProblem η σ N) (d : Row η a σ r) :
    GaugeFixing η e.p a σ r where
  toRow := d
  regular_pull_of_regular := pull_good e.toFlagSplit
  rep_compactDerivative := σ.compactDerivative_of_fin'
  split := e.split
  res _ := CompactOperator.finite
  intertwine h := by
    obtain ⟨u, hu, hw⟩ := e.sign h
    exact rotate_twist e.split (Joined.refl 1) hu hw

theorem pull_global (e : FlagSplit η V) (hf : FredholmEquation a b f i) :
    FredholmEquation (a.pull η) (b.pull η) f (i + Module.finrank ℝ V) := by
  have h (x : X) := pull_index (R := linearization (a.pull η) f x) e.split
    (hf.fredholm x) (a.pull_velocity η x) rfl
  exact
    { aGood := pull_good e hf.aGood
      bGood := hf.bGood.pull η
      equiv := fun g x => hf.equiv (η g) x
      sm := hf.sm
      fredholm := fun x => (h x).1
      index := fun x => by rw [(h x).2, hf.index] }

end

section

/-!
## Signed to absolute degree
-/

/-- Signed comparison law. -/
def Law (η : H →G G) (p : Lie G →L[ℝ] V)
    (a : AffineAction G X) (b : SmoothRepresentation G Y) (σ : SmoothRepresentation H V)
    (f : X → Y) (r : X → V) (S T : Set X) (N : ℕ) : Prop :=
  ∀ o, OrientedEquation a b f S o →
    degree (a.pull η) (target η b σ) (stack f r) T (liftMarking η p r o) =
      (N : ℤ) * degree a b f S o

theorem Law.absolute (h : Law η p a b σ f r S T N) (d : GaugeFixing η p a σ r)
    (hf : FredholmEquation a b f i)
    (gen : ∀ g, ∃ j, η j ∈ connectedComponent g)
    (down : IsolatedLocus a f S) (up : IsolatedLocus (a.pull η) (stack f r) T) :
    absDegree? (a.pull η) (target η b σ) (stack f r) T =
      (absDegree? a b f S).map (N * ·) := by
  classical
  have orient := d.orientable_iff hf gen
  unfold absDegree?
  by_cases hd : FredholmEquation a b f 0 ∧ Orientable a b f
  · have hglob := d.liftGlobal hd.1
    have ho' := orient.mpr hd.2
    obtain ⟨o, ho⟩ := hd.1.exists_orient
    rw [ite_eq_left (And.intro hglob ho'), ite_eq_left hd,
      hglob.absoluteDegree_eq ho' up (d.continuousMarking hd.1 ho),
      h o (hd.1.valid hd.2 ho down),
      hd.1.absoluteDegree_eq hd.2 down ho,
      Int.natAbs_mul, Int.natAbs_natCast]
    rfl
  · have hn : ¬ (FredholmEquation (a.pull η) (target η b σ) (stack f r) 0 ∧
        Orientable (a.pull η) (target η b σ) (stack f r)) := by
      rintro ⟨hg, ho⟩
      have eq : i = 0 := ((d.liftGlobal hf).index 0).symm.trans (hg.index 0)
      exact hd ⟨eq ▸ hf, orient.mp ho⟩
    rw [ite_eq_right hn, ite_eq_right hd]
    rfl

end

section

/-!
## Signed law by transfer

If solutions upstairs regularly cover solutions downstairs with
good vertical derivatives, we have the signed law by naturality.

In the Euler case this applies after deformation downstairs, and
after choosing a convenient row upstairs. In partial gauge fixing
applications it applies directly, typically with N = 1.
-/

theorem GaugeFixing.law (d : GaugeFixing η p a σ r)
    (up : IsolatedLocus (a.pull η) (stack f r) T)
    (sub : T ⊆ S)
    (cov : Covers (a.pull η) T a S id N)
    (rot : ∀ x ∈ T, Rotate η.dLie p (vert a r x)) :
    Law η p a b σ f r S T N := by
  intro o hf
  have hf' := d.liftValid hf up sub
  let π := ContinuousLinearMap.fst ℝ Y V
  have linagree (x) (hx : x ∈ T) :
      OperatorPair.QuasiIso (linearization (a.pull η) (stack f r) x) (linearization a f x)
        (fderiv ℝ id x) π ∧
      OperatorPair.quasiTransport (linearization (a.pull η) (stack f r) x) (linearization a f x)
        (fderiv ℝ id x) π (liftMarking η p r o x) = o x := by
    rw [fderiv_id]
    have s := hf.soundAt (sub hx)
    have hl := s.sm.differentiableAt (by simp)
    exact (d.change_pair hl s.fredholm).agree
      (hf.linearization_free (sub hx)) (hf'.linearization_free hx)
      (by rw [d.extra_velocity hl]; exact rot x hx) (o x)
  have tr :
      Transfer (a.pull η) (target η b σ) (stack f r) T a b f S
        η id (fun _ => π) N :=
    { equiv := fun _ _ => rfl
      equiv_op := fun _ _ _ => rfl
      smooth := fun _ _ => Eventually.of_forall fun _ => contDiffAt_id
      smooth_op := fun _ _ => Eventually.of_forall fun _ => contDiffAt_const
      comm := fun _ _ => Eventually.of_forall fun _ => rfl
      quasi := fun x hx => (linagree x hx).1
      maps := sub
      covers := cov }
  exact tr.degree_eq hf' hf (fun x hx => (linagree x hx).2)

omit [LieGroup G] [LieGroup H] [CompleteSpace X] in
theorem covers_one
    (uniq : ∀ x ∈ T, ∀ g, a.act g x ∈ T → ∃ h, η h = g)
    (sat : ∀ x ∈ S, ∃ g, a.act g x ∈ T) :
    Covers (a.pull η) T a S id 1 := by
  apply Degree.covers_one
  · intro x hx z hz e
    obtain ⟨g, rfl⟩ := a.q_eq_q.mp e
    obtain ⟨h, rfl⟩ := uniq x hx g hz
    exact (a.pull η).q_eq_q.mpr ⟨h, rfl⟩
  · intro x hx
    obtain ⟨g, hg⟩ := sat x hx
    exact ⟨_, hg, a.q_act g x⟩

end

end Yamabe.TorusCap.EulerDegree

end

end OAI
