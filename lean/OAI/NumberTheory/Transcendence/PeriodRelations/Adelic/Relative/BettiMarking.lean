module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Primitive
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.DiscPeriods
import OAI.NumberTheory.Transcendence.Geo.Log.SmoothPull
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.Analysis.ODE.Linear

/-!
# Explicit Betti marking
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

open AlgebraicGeometry Matrix Curves Filter
open GaussManin CategoryTheory Module Marked Betti Groups Cell
open scoped Topology Polynomial LaurentSeries

attribute [local instance 2500] Ring.toIntAlgebra AddCommGroup.toIntModule

variable {A B : Type} [CommRing A] [CommRing B]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {X : Cell (SchFT A)} {d : ℤ}

omit [DecidableEq n] [Fintype n] in
private theorem transportZ {M N V W : Type}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] {f : M →ₗ[ℤ] V} {g : N →ₗ[ℤ] W}
    {b : Basis n ℚ V} {c : Basis n ℚ W} (h : IntegralBasis f b)
    (u : M → N) (v : V →ₗ[ℤ] W) (hv : ∀ x, g (u x) = v (f x))
    (hu : Submodule.span ℤ (Set.range u) = ⊤) (hc : ∀ i, c i = v (b i)) :
    IntegralBasis g c :=
  h.transport u v hv hu hc

namespace Scale

/-- Comparison and transport, in actual periods. -/
structure Bears (s : Scale n X d) (t : ℤ) (R : Core A n) : Prop where
  frame (u) : s.Compares t u (R.frame (Sp.pt u))
  tr {x y} (p : πpath x y) : s.Transports p (R.tr p)

lemma inc_cast (g : GL n ℤ) (f : A →+* B) :
    (inc A g).val.map f = (inc B g).val := by
  ext
  simp [inc, GeneralLinearGroup.map]

lemma int_between
    {x : Pt A} {a b : Basis n ℚ (X.HB x ℚ d)}
    (ha : X.IntegralBasis _ d a) (hb : X.IntegralBasis _ d b) :
    ∃ g : GL n ℤ, Expresses (inc ℚ g).val a b := by
  obtain ⟨C,hC⟩ := ha.exists_matrix hb id LinearMap.id (fun _ => rfl)
  obtain ⟨D,hD⟩ := hb.exists_matrix ha id LinearMap.id (fun _ => rfl)
  rw [LinearMap.toMatrix_eq_basisToMatrix] at hC hD
  change _ = b.toMatrix a at hC
  change _ = a.toMatrix b at hD
  refine ⟨⟨C,D,?_,?_⟩, (Expresses.basis_iff b).mpr hC⟩ <;>
    exact Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (by
      dsimp only
      rw [Matrix.map_mul,hC,hD,Basis.toMatrix_mul_toMatrix_flip]
      simp)

variable (s : Scale n X d)

abbrev trB (R : Type) [Ring R] {x y} (p : πpath x y) :
    X.HB x R d ≃ₗ[R] X.HB y R d :=
  s.solid.tr R d p

lemma transports_iff {x y} (p : πpath x y) (g) :
    s.Transports p g ↔ Expresses (inc ℚ g).val (s.trB ℚ p ∘ s.b x) (s.b y) :=
  Iff.rfl

lemma tr_exists {x y} (p : πpath x y) : ∃ M, s.Transports p M := by
  let f (R : Type) [Ring R] := s.trB R p
  have m : X.IntegralBasis y d ((s.b x).map (f ℚ)) := by
    refine transportZ (s.integral x) (f ℤ) ((f ℚ).toLinearMap.restrictScalars ℤ)
      (s.solid.postS_tr ℤ d (algebraMap ℤ ℚ).toAddMonoidHom p) ?_ ((s.b x).map_apply _)
    rw [Set.range_eq_univ.mpr (f ℤ).surjective, Submodule.span_univ]
  obtain ⟨g,h⟩ := int_between m (s.integral y)
  exact ⟨g, h.congr_left ((s.b x).map_apply _)⟩

lemma tr_unique {x y} {p : πpath x y} {M N}
    (h : s.Transports p M) (k : s.Transports p N) : M = N := by
  rw [transports_iff] at h k
  exact Units.ext (Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)
    (h.unique k (s.b _).linearIndependent))

omit [DecidableEq n] [Fintype n] in
lemma trB_refl (R : Type) [Ring R] x :
    s.trB R (.refl x) = .refl _ _ := s.solid.tr_refl R d

omit [DecidableEq n] [Fintype n] in
lemma trB_trans (R : Type) [Ring R] {x y z} (p : πpath x y) (q : πpath y z) :
    s.trB R (p.trans q) = (s.trB R p).trans (s.trB R q) := s.solid.tr_trans R d p q

local notation "τ" => tatePeriod

lemma exists_core [Geo.Comparison] (h : Sections X s.e) (t : ℤ)
    (W : Matrix n n Ω[A⁄ℤ]) :
    ∃ R, s.Bears t R ∧ R.W = W := by
  choose tr ht using (fun {x y} p => s.tr_exists (x := x) (y := y) p)
  have ex (u) : ∃ P, s.Compares t u P := by
    obtain ⟨P,hP⟩ := h.point u (s.b (Sp.pt u))
    refine ⟨Units.mk0 _ (zpow_ne_zero t tatePeriod_ne_zero) • P, ?_⟩
    change Expresses (τ ^ (-t) • τ ^ t • P.val) _ _
    rwa [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ tatePeriod_ne_zero)]
  choose P hP using ex
  refine ⟨⟨fun x => P x.toRingHom, W, fun p => tr p, fun x => ?_, fun p q => ?_⟩,
    ⟨fun u => by simpa using hP u, fun p => ht p⟩,rfl⟩
  · apply s.tr_unique (ht _)
    rw [transports_iff, map_one, trB_refl]
    exact Expresses.one _
  · apply s.tr_unique (ht _)
    rw [transports_iff, map_mul, trB_trans]
    simp_rw [transports_iff] at ht
    exact ((ht p).map (s.trB ℚ q).toLinearMap).trans (ht q)

omit [DecidableEq n] [Fintype n] in
lemma exists_scale [Geo.Comparison] (k : Solid X) (e : Basis n A (X.HN d))
    (h : Sections X e) :
    ∃ s : Scale n X d, s.e = e := by
  have ex (x : Pt A) : ∃ b : Basis n ℚ (X.HB x ℚ d), X.IntegralBasis x d b := by
    rw [← Sp.pt_toRingHom x]
    exact h.int _
  choose b hb using ex
  exact ⟨⟨k,e,b,hb⟩,rfl⟩

variable {f : A →+* B} {Y : Cell (SchFT B)}
variable {g : Y.Along X (Sp.map f)}

/-- Change-base of scales (commuting de Rham and Betti bases). -/
structure Moves (s' : Scale n Y d) (g : Y.Along X (Sp.map f)) : Prop where
  dR (j) : g.pullN d (s.e j) = s'.e j
  betti {x y} (h : pi f y = x) (j) : g.pullB ℚ d h (s.b x j) = s'.b y j

omit [DecidableEq n] [Fintype n] in
lemma move_exists (k : Solid Y) (hg : g.IsCart) (bc : IsBC f (g.pullN d)) :
    ∃ s' : Scale n Y d, s.Moves s' g := by
  let r (R : Type) [Ring R] (y : Pt B) := hg.pullBEquiv R d (show pi f y = pi f y from rfl)
  refine ⟨⟨k, bc.basis s.e, fun y => (s.b (pi f y)).map (r ℚ y), fun y => ?_⟩,
    fun j => (bc.basis_apply s.e j).symm, fun h j => ?_⟩
  · refine transportZ (s.integral (pi f y)) (r ℤ y) ((r ℚ y).toLinearMap.restrictScalars ℤ)
      (g.postS_pullB d _ (algebraMap ℤ ℚ).toAddMonoidHom) ?_ ((s.b _).map_apply _)
    rw [Set.range_eq_univ.mpr (r ℤ y).surjective, Submodule.span_univ]
  · cases h
    exact ((s.b _).map_apply (r ℚ _) j).symm

variable {s} {s' : Scale n Y d}

omit [DecidableEq n] [Fintype n] in
lemma move_tr (s : Scale n X d) (s' : Scale n Y d) (g : Y.Along X (Sp.map f))
    {x y} (p : πpath x y) (b : X.HB (pi f x) ℚ d) :
    g.pullB ℚ d rfl (s.trB ℚ (p.map (pi f)) b) =
      s'.trB ℚ p (g.pullB ℚ d rfl b) := by
  induction p with | mk p =>
    exact g.pullB_trPath ℚ d s'.solid s.solid p (p.map (pi f).continuous) (fun _ => rfl) rfl rfl b

lemma Moves.compares [Geo.Comparison] (k : s.Moves s' g)
    {u t P} (h : s.Compares t (u.comp f) P) :
    s'.Compares t u P := by
  have hp := Geo.hol_pt_comp (rfl : u.comp f = u.comp f)
  refine ((show Expresses _ _ _ from h).map (g.pullB ℂ d hp)).congr (fun j => ?_) (fun j => ?_)
  · dsimp only [Function.comp_apply]
    rw [← k.betti hp]
    exact (g.postS_pullB d _ (algebraMap ℚ ℂ).toAddMonoidHom _).symm
  · dsimp only [Function.comp_apply]
    rw [← k.dR]
    exact (g.periodN_pullN rfl _).symm

lemma Moves.transports (k : s.Moves s' g)
    {x y} (p : πpath x y) {M} (h : s.Transports (p.map (pi f)) M) :
    s'.Transports p M := by
  rw [transports_iff] at h ⊢
  refine (h.map (g.pullB ℚ d rfl)).congr (fun j => ?_) (k.betti rfl)
  exact (move_tr s s' g p _).trans (congrArg _ (k.betti rfl j))

lemma Bears.pull [Geo.Comparison] {R t} (h : s.Bears t R) (k : s.Moves s' g) :
    s'.Bears t (R.pull f) where
  frame u := k.compares (by
    change s.Compares _ _ (R.frame ((Sp.map f).pt _))
    rw [Geo.hol_pt_comp rfl]
    exact h.frame _)
  tr p := k.transports p (h.tr _)

lemma Compares.basis [HBFinite] {t u P} (h : s.Compares t u P) :
    FormsBasis ℂ (X.periodN u d ∘ s.e) :=
  (Expresses.inv (g := Units.mk0 _ (zpow_ne_zero (-t) tatePeriod_ne_zero) • P)
    h).formsBasis ((s.b _).formsBasis.map_bc (X.isBaseChange_castB _ _ ℚ ℂ).isBC)

lemma Bears.parallel [HBFinite] {R t} (h : s.Bears t R)
    {u v} (p : πpath (Sp.pt u) (Sp.pt v)) (a : Pt A → GL n ℤ)
    (e : R.tr p * a (Sp.pt u) = a (Sp.pt v)) (j) :
    s.trB ℂ p (∑ i, (R.lift a (Sp.pt u)).val i j • X.periodN u d (s.e i)) =
      ∑ i, (R.lift a (Sp.pt v)).val i j • X.periodN v d (s.e i) := by
  have q := (transports_iff ..).mp (h.tr p)
  let bet x := X.castB x d ℚ ℂ ∘ s.b x
  have r : Expresses (inc ℂ (R.tr p)).val (s.trB ℂ p ∘ bet _) (bet _) := by
    rw [← inc_cast _ (algebraMap ℚ ℂ)]
    exact (q.mapₛₗ (X.isBaseChange_castB ..).isBC.linearMap).congr_left fun i =>
      s.solid.postS_tr ℚ d (algebraMap ℚ ℂ).toAddMonoidHom p _
  let c x := τ ^ t • (inc ℂ (a x)).val
  let b x j := ∑ i, c x i j • bet x i
  have m x : Expresses (c x) (b x) (bet x) := ⟨fun _ => rfl⟩
  have m' w : Expresses (R.lift a (Sp.pt w)).val (b (Sp.pt w)) (X.periodN w d ∘ s.e) := by
    have H : Expresses (τ ^ (-t) • _) (bet (Sp.pt w)) _ := h.frame w
    have h' := (m _).trans H
    unfold c at h'
    rw [smul_mul_assoc, mul_smul_comm, zpow_neg,
      inv_smul_smul₀ (zpow_ne_zero _ tatePeriod_ne_zero)] at h'
    exact h'
  refine (congrArg _ ((m' u).eq j).symm).trans (Eq.trans ?_ ((m' v).eq j))
  have h' := ((m _).map (s.trB ℂ p).toLinearMap).trans r
  unfold c at h'
  rw [mul_smul_comm, ← Units.val_mul, ← map_mul, e] at h'
  exact congrFun (h'.left_unique (m _)) j

end Scale

namespace GenericFiber

variable {K : Type} [Field K] {D : K[X]} {σ : K →+* ℂ} {z : ℂ}

structure Needle (D : K[X]) (σ : K →+* ℂ) (z : ℂ) where
  ev : ℂ → Loc D →+* ℂ
  eval : ∀ᶠ w in 𝓝 z, Eval D σ w (ev w)

namespace Needle

lemma exists_of_mem (h : z ∈ Domain D σ) : Nonempty (Needle D σ z) := by
  classical
  choose f hf using fun w (hw : w ∈ Domain D σ) => Eval.exists_iff.mpr hw
  refine ⟨⟨fun w => if hw : w ∈ Domain D σ then f w hw else f z h, ?_⟩⟩
  filter_upwards [(isOpen_domain D σ).eventually_mem h] with w hw
  simpa only [dite_eq_left hw] using hf w hw

variable (c : Needle D σ z)

abbrev pt (w) := Sp.pt (c.ev w)

lemma here : Eval D σ z (c.ev z) := c.eval.self_of_nhds

lemma analytic (a) : AnalyticAt ℂ (fun w => c.ev w a) z := by
  obtain ⟨f,h,e⟩ := analytic_loc σ a
  exact (h _ c.here.mem).congr (c.eval.mono fun _ => e _ _)

lemma cont : ContinuousAt c.pt z :=
  (Sp.isEmbedding_toRingHom _).continuousAt_iff.mpr <|
    continuousAt_pi.mpr fun a => by simpa [pt] using (c.analytic a).continuousAt

end Needle

structure Moored (R : Core A n) (U : Set (Pt A)) (a : Pt A → GL n ℤ) : Prop where
  opens : IsOpen U
  flat {x y} (p : Path x y) : (∀ t, p t ∈ U) → R.tr (.mk p) * a x = a y

lemma Moored.pull {R : Core A n} {U a} (h : Moored R U a) (f : A →+* B) :
    Moored (R.pull f) (pi f ⁻¹' U) (a ∘ pi f) where
  opens := h.opens.preimage (pi f).continuous
  flat p := h.flat (p.map (pi f).continuous)

lemma flow_deriv
    [Cell.HBFinite] {X : Cell (SchFT (Loc D))} {s : Scale n X d}
    {t R U a op} (h : s.Bears t R) (k : Moored R U a)
    (c : Needle D σ z) (hz : c.pt z ∈ U)
    (hf : Flow X d op) (M : Matrix n n (Loc D))
    (e : ∀ j, op (s.e j) = ∑ i, M i j • s.e i) (i j) :
    HasDerivAt (fun w => (R.lift a (c.pt w)).val i j)
      ((- M.map (c.ev z) * (R.lift a (c.pt z)).val) i j) z := by
  let f i w := (R.lift a (c.pt w)).val i j
  obtain ⟨r, hr, sub, sol⟩ := OAI.Analysis.ODE.Linear.matrix _ (fun i j => c.analytic (M i j))
    _ (c.eval.and (c.cont.eventually (k.opens.eventually_mem hz)))
  obtain ⟨g,init,der⟩ := sol (fun i => f i z)
  let V := Metric.ball z r
  let u : V := ⟨z, Metric.mem_ball_self hr⟩
  have : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_ball _ _).isPathConnected ⟨_, u.property⟩)
  let b : LineProbe D σ V := ⟨fun w => c.ev w, fun w => (sub w.property).1⟩
  obtain ⟨x,hx⟩ := hf ⟨V, Metric.isOpen_ball⟩ b s.e M e g (fun i w => der i w w.property)
  suffices f i =ᶠ[𝓝 z] g i by
    rw [Matrix.neg_mul, Matrix.neg_apply]
    simpa only [init] using! (der i z u.property).congr_of_eventuallyEq this
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  let v : V := ⟨w, hw⟩
  let p := PathConnectedSpace.somePath u v
  let q : Path (Sp.pt (b.eval u)) (Sp.pt (b.eval v)) := p.map b.probe.continuous
  refine Fintype.linearIndependent_iffₛ.mp (Scale.Compares.basis (h.frame (b.eval v))).linearIndependent
    (fun l => f l w) (fun l => g l w) ?_ i
  refine (h.parallel (.mk q) a (k.flat q fun r => (sub (p r).property).2) j).symm.trans ?_
  have h0 := hx u
  simp_rw [show ∀ i, g i u.val = f i z from init] at h0
  exact (congrArg (s.trB ℂ (.mk q)) h0.symm).trans <|
    (s.solid.tr_ev ℂ d q b.probe p.toContinuousMap (fun _ => rfl)
      p.source p.target (e₀ := rfl) (e₁ := rfl) x).trans (hx v)

/-! ## Slicing parallel to an axis

Use the Katz operator relative to the *other* coordinate.
This gives algebraicity of a directional GaussManin matrix. The
differential equation is immediate on any slice, by
naturality relative to specialization.

As in GaussManin.Connection.
-/

variable (A) in
structure Axis where
  B : Type
  [commRing : CommRing B]
  poly : B[X] →+* A
  ét : poly.Etale

namespace Axis

attribute [instance] commRing

open Polynomial LogFam LogSch

variable (a : Axis A)

abbrev t := a.poly Polynomial.X
abbrev const := a.poly.comp Polynomial.C
abbrev proj := unitsMap (Sp.map a.const)

def dt : a.proj.OneForm :=
  a.proj.family.diff.dx (spScalars _ a.t)

def Slice (f : A →+* Loc D) : Prop :=
  f a.t = coord D ∧ ∃ k, f.comp a.const = (Loc.c D).comp k

lemma fp : a.const.FinitePresentation :=
  RingHom.FinitePresentation.comp (by
    let := a.poly.toAlgebra
    have : Algebra.Etale a.B[X] A := a.ét
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance)
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

lemma chart (x : Sp A) :
    (Sp.map a.const).Chart x (fun _ : Unit => spScalars _ a.t x ()) := by
  rw [spScalars, Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  exact Sp.chart_map a.fp (a.ét.formallyEtale.formalChart_polynomial Polynomial.X (by simp)) x

lemma dt_basis (x : Sp A) :
    ∃ b : Basis Unit ((Sp A).Os x) ((a.proj.family.diff.stalk x).Omega),
      b () = a.dt x () := by
  have s : a.proj.IsStrict := unitsMap_strict _
  exact ⟨a.proj.family.strictBasis (s x) (a.chart x),
    a.proj.family.strictBasis_apply (s x) (a.chart x) ()⟩

variable {J : Type} [SmallCategory J]

lemma transv {F : J ⥤ SchFT A} (sm : ∀ j, Smooth (F.obj j).π) :
    Transverse (F ⋙ ofSFT _) a.proj a.dt := by
  constructor
  · intro x z
    obtain ⟨b,hb⟩ := a.dt_basis x
    have h := b.sum_repr z
    rw [Fintype.sum_unique, hb] at h
    exact ⟨_,h⟩
  · intro j
    refine unimodular_strict _ _ _ (unitsMap_strict _)
      (Scheme.Hom.smooth_iff_forall_smoothAt.mp (sm j)) (fun x => ?_)
    obtain ⟨b,hb⟩ := a.dt_basis x
    exact ⟨b.coord (), by rw [← hb]; simp⟩

variable (W : Cell J) {F : J ⥤ SchFT A}

def op (F : J ⥤ SchFT A) (d : ℤ) :
    AddMonoid.End ((W.map F).HN d) :=
  pullOp (W.mapN F d) (katz (F ⋙ ofSFT _) a.proj a.dt W d)

lemma op_eq (x) :
    W.mapN F d (a.op W F d x) =
      katz (F ⋙ ofSFT _) a.proj a.dt W d (W.mapN F d x) :=
  map_pullOp _ _ _

variable {f : A →+* Loc D} {G : J ⥤ SchFT (Loc D)}

lemma map_pull (b : SFT.CartNat (Sp.map f) G F) (x) :
    W.mapN G d ((W.cartAlong b).pullN d x) =
      b.units.hcell W d (W.mapN F d x) :=
  W.mapN_pull b x

attribute [local irreducible] DR DMap.hcell katz

lemma natural (hf : a.Slice f) (b : SFT.CartNat (Sp.map f) G F)
    (sm : ∀ j, Smooth (F.obj j).π) (sm' : ∀ j, Smooth (G.obj j).π) (x) :
    cellOp W G d ((W.cartAlong b).pullN d x) =
      (W.cartAlong b).pullN d (a.op W F d x) := by
  obtain ⟨ht,k,hk⟩ := hf
  have c : unitsMap (Sp.map f) ≫ a.proj =
      Loc.proj D ≫ unitsMap (Sp.map k) := by
    rw [proj, Loc.proj, ← unitsMap_comp, ← unitsMap_comp, ← Sp.map_comp, hk, Sp.map_comp]
  apply (W.mapN G d).injective
  rw [cell_katz, map_pull, map_pull, op_eq]
  refine DMap.katz_hcell _ c ?_ (transv _ sm) (cell_transverse sm') _
  rw [dt, DiffSh.Allows.sections_dx, Loc.dt]
  congr 1
  exact (unitsMap_mapSec ..).trans (congrArg _ ht)

end Axis

def matrix (s : Scale n X d) (op : AddMonoid.End (X.HN d)) : Matrix n n A :=
  s.e.toMatrix (op ∘ s.e)

omit [DecidableEq n] in
lemma matrix_eq (s : Scale n X d) (op : AddMonoid.End (X.HN d)) :
    Expresses (matrix s op) (op ∘ s.e) s.e :=
  .basis _ _

/-- Equation on each slice; along the axes, specialization
of a global GaussManin matrix. -/
def Sliced (s : Scale n X d) (M : Axis A → Matrix n n A) : Prop :=
  ∀ {K : Type} [Field K] {D : K[X]} (f : A →+* Loc D),
    ∃ N : Matrix n n (Loc D), (∀ a : Axis A, a.Slice f → (M a).map f = N) ∧
      ∀ {t R U a} (_ : s.Bears t R) (_ : Moored R U a)
        {σ z} (c : Needle D σ z) (_ : pi f (c.pt z) ∈ U) (i j),
      HasDerivAt (fun w => (R.lift a (pi f (c.pt w))).val i j)
        ((- N.map (c.ev z) * (R.lift a (pi f (c.pt z))).val) i j) z

lemma sliced_diag [StiffGeometry] [Geo.Comparison] [AnRegular] [LogFam.EvalFacts]
    {J : Type} [SmallCategory J] (W : Cell J) (F : J ⥤ SchFT A)
    (sm : ∀ j, Smooth (F.obj j).π) (pr : ∀ j, IsProper (F.obj j).π)
    (tidy : Tidy (W.map F)) (s : Scale n (W.map F) d) :
    Sliced s (fun a => matrix s (a.op W F d)) := by
  intro K _ D f
  let G := SFT.baseChangeDiag F (Sp.map f)
  let b : SFT.CartNat _ G F := SFT.cartNat F (Sp.map f)
  have sm' (j) : Smooth (G.obj j).π :=
    MorphismProperty.of_isPullback (P := @Smooth) (b.app j).pb (sm j)
  have pr' (j) : IsProper (G.obj j).π :=
    MorphismProperty.of_isPullback (P := @IsProper) (b.app j).pb (pr j)
  let x : Fiber _ f := ⟨W.map G, W.cartAlong b, W.isCart_cartAlong b⟩
  obtain ⟨s',k⟩ := s.move_exists ((W.map G).stiff_of_smooth _ (fun _ => pr' _) (fun _ => sm' _))
    (W.isCart_cartAlong b) (tidy.bc x d)
  refine ⟨matrix s' (cellOp W G d), fun a ha => ?_, fun h u _ _ c hz =>
    flow_deriv (h.pull k) (u.pull f) c hz (FlowProof.flow_cell G sm' W d) _ (matrix_eq ..).eq⟩
  refine (Expresses.basis_iff s'.e).mp
    (((matrix_eq s (a.op W F d)).mapₛₗ ((W.cartAlong b).pullN d)).congr (fun j => ?_) k.dR)
  simpa only [Function.comp_apply, ← k.dR] using
    (a.natural W ha b sm sm' (s.e j)).symm

lemma sliced [StiffGeometry] [Geo.Comparison] [AnRegular] [LogFam.EvalFacts] (t : Tidy X)
    (pr : ∀ j, IsProper (X.X j).π) (s : Scale n X d) :
    ∃ M, Sliced s M := by
  obtain ⟨W,h⟩ := induce X
  have sm := t.smooth
  revert t s
  rw [←h]
  intro t s
  exact ⟨_, sliced_diag W (inducedFunctor X.X) sm pr t s⟩

end GenericFiber

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative
