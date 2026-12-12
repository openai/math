module

import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin.Horizontality
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin.Coordinates
import OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.Calibration
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.HodgeCoordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.LogarithmicCells
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.LogBundle
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.IteratedPeriods.FlatBettiFrames
import OAI.Analysis.MultivariableLinearODE
import all OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.MarkedCharts

-- To reuse the analysis lemma "dual" (wrapping ODE pulse for row derivatives
-- via inversion, including differentiability; internal there).

/-!
# GriffithsVariation: period derivatives in flat coordinates on a tile

For any marking by probe classes as packaged below (on Y or an iso),
differentiate period sections of the interior model Y, using the
algebraic Katz operators of a logarithmic model.

Using/adapting this project throughout, in particular
GaussManin and FiltrationOrderLaws.Angle (the generators trick as in Shine;
also cf. V.Slice).

Outline:
* On a tile, use the pulse of GaussManin to step horizontally in a coordinate
  direction. Dualizing and applying ODE/columns analysis of MarkedSpread,
  we can read off period derivatives along any directions.
  Works with generators, including among them a chosen de Rham class.
* Through any point, one can get such tiles with Betti markings
  (using Probe charts).
* Thus a holomorphic parameter family with its own Betti marking
  (FlatBettiFrame) lifts locally to such a tile compatibly with the markings:
  along any path starting at the chosen point, compare with
  tile sections via transport.
* Thus FlatBettiFrame.diff: period derivatives via Katz.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.PeriodDerivatives

open Function Filter _root_.Topology
open CategoryTheory AlgebraicGeometry Matrix Cell
open OAI.NumberTheory.Transcendence.PeriodRelations.Marked.LogRecipe OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber
open OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

variable {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    {ι : Type} [Fintype ι] {t : ι → A} {c : CoordinatePatch k t}
    {Z Y : Cell (SchFT A)} {d : ℤ} {n : Type}

/-- A trivialization of Betti cohomology on a tile by sections. -/
structure LocalBettiFrame (c : CoordinatePatch k t) (Z : Cell (SchFT A)) (d : ℤ) (n : Type) where
  val (z : c.s) : Z.HB (c.probe z) ℂ d ≃ₗ[ℂ] (n → ℂ)
  supplied (v : n → ℂ) : ∃ b, ∀ z : c.s, val z (Z.evB ℂ d c.probe z rfl b) = v

namespace LocalBettiFrame
variable (h : LocalBettiFrame c Z d n)

open Classical in
/-- A period section in those coordinates (junk off tile). -/
def read (z : ι → ℂ) : Z.HN d →ₛₗ[(c.pt z).toRingHom] (n → ℂ) :=
  if hz : z ∈ c.s then (h.val ⟨z, hz⟩).toLinearMap.comp (Z.periodN _ d) else 0

lemma read_eq (z : c.s) (x) :
    h.read z x = h.val z (Z.periodN (c.p z).toRingHom d x) := by
  rw [read, dite_eq_left z.property]
  rfl

/-! Evaluate also after transporting from an isomorphic cell.
Matching flat sections, as in Varnish's ticks. -/
variable {m : Type} [Fintype m] (f : Z ≅ Y)

def song (z : ι → ℂ) : Y.HN d →ₛₗ[(c.pt z).toRingHom] (n → ℂ) :=
  (h.read z).comp (pullN d f.hom)

def hum (e : m → Y.HN d) (z : ι → ℂ) : Matrix n m ℂ :=
  Matrix.of fun j l => h.song f z (e l) j

variable [Geo.Comparison]

attribute [local implicit_reducible] CoordinatePatch.probe

lemma matches_probe (e : m → Y.HN d) (v : n → ℂ) :
    ∃ b, ∀ z : c.s, ∀ w, ConnectionEquation c e b z w ↔ h.hum f e z *ᵥ w = v := by
  obtain ⟨b, bval⟩ := h.supplied v
  obtain ⟨b, rfl⟩ := (pullS_bijective_of_isIso (SFT.anProbe c.probe) ℂ d f.hom).2 b
  refine ⟨b, fun z w => ?_⟩
  have inj := (pullS_bijective_of_isIso (SFT.anFunctor (c.probe z)) ℂ d f.hom).1
  rw [ConnectionEquation, ← inj.eq_iff, pullS_evB, ← (h.val z).injective.eq_iff, bval]
  -- transport periods
  have match_col (l) :
      h.val z (pullS _ ℂ d f.hom (Y.periodN _ d (e l))) = (h.hum f e z).col l := by
    change _ = h.read _ (pullN d f.hom (e l))
    rw [read_eq, period_pull]
    rfl
  rw [mulVec_eq_sum]
  simp only [map_sum, map_smul, match_col, op_smul_eq_smul]
  rfl

section Interior

variable [Betti.AnRegular]
    {J : Type} [SmallCategory J] {W : Cell J} {F : J ⥤ SchFT A}
    (f : Z ≅ W.map F)
    {a : ι → Axis A} (ax : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates k A t a)
    (smooth : ∀ j, Smooth (F.obj j).π)
    (stable : Stable (W.map F) d c.probe)

include ax smooth stable

-- Following FiltrationOrderLaws.turning. The classes e needn't form a basis.
lemma hum_der [DecidableEq ι]
    {e : m → (W.map F).HN d} {M : ι → Matrix m m A}
    (coeff : ∀ i j, (a i).op W F d (e j) = ∑ l, M i l j • e l)
    {z} (hz : z ∈ c.s) (j : n) (i : ι) :
    HasDerivAt (fun y => h.hum f e (update z i y) j)
      (h.hum f e z j ᵥ* ((M i).map (c.pt z))) (z i) := by
  let u := update z i
  let f' y := h.hum f e (u y) j
  have origin : f' (z i) = h.hum f e z j := by simp [f', u]
  rw [← origin]
  refine OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.dual f' _ _ fun w => ?_
  obtain ⟨g, init, dg, flat⟩ := coordinate_solution ax smooth stable coeff hz i w
  refine ⟨g, init, dg, ?_⟩
  obtain ⟨b, beats⟩ := h.matches_probe f e (h.hum f e z *ᵥ w)
  filter_upwards [flat] with y hy
  obtain ⟨_, step⟩ := hy
  rw [origin]
  exact congrFun ((beats ..).mp (step b ((beats ..).mpr rfl))) j

lemma verse
    {e : m → (W.map F).HN d} {M : ι → Matrix m m A}
    (coeff : ∀ i j, (a i).op W F d (e j) = ∑ l, M i l j • e l)
    {z} (hz : z ∈ c.s) (l : m) (j : n) :
    AnalyticAt ℂ (fun y => h.song f y (e l) j) z ∧
      ∀ q, fderiv ℂ (fun y => h.song f y (e l) j) z q =
        ∑ i, q i * h.song f z ((a i).op W F d (e l)) j := by
  classical
  let v y := h.hum f e y j
  let D i y := - ((M i).map (c.pt y))ᵀ
  have der {y} (hy : y ∈ c.s) i :
      HasDerivAt (fun w => v (update y i w)) (- (D i y *ᵥ v y)) (y i) := by
    simpa only [D, neg_mulVec, neg_neg, mulVec_transpose] using
      h.hum_der f ax smooth stable coeff hy j i
  have hol := OAI.Analysis.analyticAt_of_matrix_partialDerivatives D v
    ((c.isOpen.eventually_mem hz).mono fun _ hy _ =>
      ⟨fun _ _ => (c.hol _ _ hy).continuousAt.neg, der hy _⟩)
  refine ⟨analyticAt_pi_iff.mp hol l, fun q => ?_⟩
  change fderiv ℂ (fun y => v y l) z q = _
  rw [fderiv_apply hol.differentiableAt]
  change fderiv ℂ v z q l = _
  rw [OAI.Analysis.fderiv_mulVec_of_partialDerivatives (fun i => D i z) _ hol (der hz)]
  rw [sum_mulVec, ← Finset.sum_neg_distrib, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [D]
  rw [smul_mulVec, neg_mulVec, smul_neg, neg_neg, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [coeff]
  simp only [map_sum, map_smulₛₗ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

lemma lyric [Fintype n]
    (fin : Module.Finite A ((W.map F).HN d))
    {z} (hz : z ∈ c.s) (x) :
    AnalyticAt ℂ (fun y => h.song f y x) z ∧
      ∀ q, fderiv ℂ (fun y => h.song f y x) z q =
        ∑ i, q i • h.song f z ((a i).op W F d x) := by
  -- Include x in a generating tuple (adapted from FiltrationOrderLaws.Shine, gen).
  classical
  obtain ⟨s, hs⟩ := fin.fg_top
  let r := insert x s
  let e : r → _ := Subtype.val
  choose cols form using fun i j =>
    show ∃ p : r → A, ∑ l, p l • e l = (a i).op W F d (e j) from
      (Submodule.mem_span_range_iff_exists_fun A).mp
        (Submodule.span_mono (fun y hy => show y ∈ Set.range e from
          ⟨⟨y, Finset.mem_insert_of_mem (show y ∈ s from hy)⟩, rfl⟩) (hs.ge trivial))
  have step := h.verse f ax smooth stable (M := fun i => Matrix.of fun l j => cols i j l)
    (fun i j => (form i j).symm) hz ⟨x, Finset.mem_insert_self ..⟩
  have hol : AnalyticAt ℂ (fun y => h.song f y x) z :=
    analyticAt_pi_iff.mpr fun j => (step j).1
  refine ⟨hol, fun q => funext fun j => ?_⟩
  have ej := (step j).2 q
  rw [fderiv_apply hol.differentiableAt] at ej
  rw [Finset.sum_apply]
  exact ej

end Interior

omit [Geo.Comparison] in
lemma pull_shift {Y' : Cell (SchFT A)} (e : Y = Y') (x : Y.HN d) :
    pullN d (f ≪≫ eqToIso e).hom (Katz.shift (Geo.N A) e d x) =
      pullN d f.hom x := by
  subst Y'
  rw [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  rfl

open FilteredBundleTheory

/-- Differentiate period sections, in terms of log Katz operators. -/
lemma differentiates [BettiMarkingLaws] [CohomologyFiberLaws] [Betti.AnRegular]
    [Algebra.Smooth k A] [IsRegularRing A] [Fintype n]
    {J : Type} [SmallCategory J] (W : Cell J) (F : J ⥤ SNC A)
    (e : Z ≅ inside (W.map F))
    {a : ι → Axis A} (ax : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates k A t a)
    {z} (hz : z ∈ c.s) (x) :
    AnalyticAt ℂ (fun y => h.read y (enter _ e d x)) z ∧
      ∀ q, fderiv ℂ (fun y => h.read y (enter _ e d x)) z q =
        ∑ i, q i • h.read z (enter _ e d (Log.op W F (a i) d x)) := by
  have g : inside (W.map F) = W.map (Log.interior F) := splice W F _
  let f := e ≪≫ eqToIso g
  have out y u : h.song f y (Log.openClass W F d u) = h.read y (enter _ e d u) :=
    congrArg (h.read y) (pull_shift e g _)
  have hy : Compatible (W.map (Log.interior F)) := ⟨_, ⟨eqToIso g⟩⟩
  have s : Stable (W.map (Log.interior F)) d c.probe :=
    stable_of_stiff ((BettiMarkingLaws.solid hy).comp c.probe) d
  simpa only [Log.restrict_op, out] using
    h.lyric f ax (Log.interior_sm F) s (CohomologyFiberLaws.bundle (algebraMap k ℂ) hy d).finite hz
      (Log.openClass W F d x)

end LocalBettiFrame

open OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.Calibration

-- Charts shrinking on the subtype c.s; bring back to a tile.
lemma around [Algebra.Smooth k A] {a : ι → Axis A} (ax : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates k A t a)
    (hs : Etale.BettiStiff Z)
    (p : A →ₐ[k] ℂ)
    (b : (n → ℂ) ≃ₗ[ℂ] Z.HB (Sp.pt p.toRingHom) ℂ d) :
    ∃ (c : CoordinatePatch k t) (h : LocalBettiFrame c Z d n) (z : c.s) (hp : c.p z = p),
      ∀ v, ∃ w,
        (∀ y, h.val y (Z.evB ℂ d c.probe y rfl w) = v) ∧
        Z.evB ℂ d c.probe z (congrArg (fun r : A →ₐ[k] ℂ => Sp.pt r.toRingHom) hp) w = b v := by
  obtain ⟨c, z, rfl, -⟩ := covering ax p
  let := c.isOpen.locallyCompactSpace
  let : StronglyLocallyContractibleSpace (ι → ℂ) := Betti.BettiRegular.normed.slc
  let := c.isOpen.stronglyLocallyContractibleSpace
  have := charts_of_stiff Z c.probe ℂ d (hs.comp c.probe)
  obtain ⟨V, hz, -, extend, ho, bij, center, -⟩ := this z _ isOpen_univ (Set.mem_univ _)
  obtain ⟨S, hs, rfl⟩ := isOpen_induced_iff.mp ho
  let t' := c.s ∩ S
  let c' := c.shrink t' (c.isOpen.inter hs) Set.inter_subset_left
  let i : C(c'.s, ↥(Subtype.val ⁻¹' S : Set c.s)) :=
    ⟨fun y => ⟨⟨y, y.property.1⟩, y.property.2⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let sec := (Z.resB ℂ d c'.probe (c.probe.restrict _) i (fun _ => rfl)).comp
    (extend.comp b.toLinearMap)
  let ev (y : c'.s) : (n → ℂ) ≃ₗ[ℂ] Z.HB (c'.probe y) ℂ d :=
    b.trans (.ofBijective ((Z.evB ℂ d (c.probe.restrict _) (i y) rfl).comp extend)
      (bij _ (i y).property))
  have eq (y : c'.s) v : Z.evB ℂ d c'.probe y rfl (sec v) = ev y v := Z.evB_resB ..
  have back v y : (ev y).symm (Z.evB ℂ d c'.probe y rfl (sec v)) = v := by
    rw [eq, LinearEquiv.symm_apply_apply]
  let et : LocalBettiFrame c' Z d n := ⟨fun y => (ev y).symm, fun v => ⟨_, back v⟩⟩
  let z' : c'.s := ⟨z, z.property, hz⟩
  exact ⟨c', et, z', rfl, fun v => ⟨_, back v, (eq z' v).trans (center _)⟩⟩

/-! ## Work along any holomorphic parameter family with flat marking -/

open Module
open scoped unitInterval

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (k V) in
public structure LocalEvaluationFamily (A : Type) [CommRing A] [Algebra k A] where
  U : Set V
  op : IsOpen U
  g : V → A →+* ℂ
  base : ∀ y ∈ U, (g y).comp (algebraMap k A) = algebraMap k ℂ
  hol : ∀ a, AnalyticOnNhd ℂ (fun y => g y a) U

@[expose] public def LocalEvaluationFamily.pt (s : LocalEvaluationFamily k V A) : C(s.U, (Sp A).pt ℂ) :=
  ⟨fun y => Sp.pt (s.g y), Sp.continuous_pt fun a => (s.hol a).continuousOn.domRestrict⟩

/-- Test in a parameter family with a Betti marking. -/
public structure FlatBettiFrame (s : LocalEvaluationFamily k V A) (Z : Cell (SchFT A)) (d : ℤ) (n : Type) where
  b (y : s.U) : Basis n ℚ (Z.HB (Sp.pt (s.g y)) ℚ d)
  flat (p : C(I, s.U)) (j : n) : ∃ w, ∀ t,
    Z.evB ℚ d (s.pt.comp p) t rfl w = b (p t) j

namespace LocalEvaluationFamily

variable (s : LocalEvaluationFamily k V A)

def a (y : s.U) : A →ₐ[k] ℂ :=
  ⟨s.g y, DFunLike.congr_fun (s.base y y.property)⟩

@[expose] public def see (t : ι → A) (x : V) : ι → ℂ := s.g x ∘ t

public lemma analytic {x} (hx : x ∈ s.U) : AnalyticAt ℂ (s.see t) x :=
  analyticAt_pi_iff.mpr fun _ => s.hol _ _ hx

lemma near (x : s.U) (z : c.s) (hp : c.p z = s.a x) :
    ∀ᶠ y : s.U in 𝓝 x, s.see t y ∈ c.s ∧ c.pt (s.see t y) = s.a y := by
  have tend : Tendsto s.a (𝓝 x) (nearPt (c.p z)) := by
    rw [hp]
    exact tendsto_comap_iff.mpr (tendsto_pi_nhds.mpr fun r =>
      (s.hol r).continuousOn.domRestrict.continuousAt)
  exact tend.eventually (c.openImage z.property)

end LocalEvaluationFamily

namespace FlatBettiFrame

variable {s : LocalEvaluationFamily k V A} (R : FlatBettiFrame s Z d n) [Fintype n] [Geo.Comparison]

open Classical in
/-- Period sections in test coordinates, junk outside the open set. -/
public def view (y : V) : Z.HN d →ₛₗ[s.g y] (n → ℂ) :=
  if hy : y ∈ s.U then
    (LinearEquiv.ofBijective _ (readout_bijective (R.b ⟨y, hy⟩))).symm.toLinearMap.comp
      (Z.periodN (s.g y) d)
  else 0

public lemma is_view (y : s.U) (x : Z.HN d) :
    readout (R.b y) (R.view y x) = Z.periodN (s.g y) d x := by
  rw [view, dite_eq_left y.property]
  exact (LinearEquiv.ofBijective _ (readout_bijective _)).apply_symm_apply _

attribute [local implicit_reducible] LocalEvaluationFamily.pt

omit [Geo.Comparison] in
-- transport of marked complex combinations
lemma tr (hs : Z.Stiff (SFT.anOver _) s.pt)
    {x y : s.U} (p : Path x y) (v : n → ℂ) :
    hs.trPath ℂ d p (readout (R.b x) v) = readout (R.b y) v := by
  -- as Slab.liftBetti
  choose c hc using R.flat p.toContinuousMap
  let f := (algebraMap ℚ ℂ).toAddMonoidHom
  let w := ∑ j, v j • Z.postS _ d f (c j)
  have eq (t : I) (z : s.U) (h : p.toContinuousMap t = z) :
      Z.evB ℂ d (s.pt.comp p.toContinuousMap) t (congrArg s.pt h) w =
        readout (R.b z) v := by
    subst z
    simp only [w, map_sum, map_smul, readout_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    rw [← hc j t]
    exact (Z.postS_evB _ _ _ _ _ _ _).symm
  rw [← eq _ _ p.source, ← eq _ _ p.target]
  exact hs.trPath_path ..

attribute [local implicit_reducible] CoordinatePatch.probe

omit [Geo.Comparison] in
lemma period_cast (z : c.s) {p : A →+* ℂ} (e : (c.p z).toRingHom = p) (w)
    (u : Z.HN d) (h : Z.evB ℂ d c.probe z (congrArg Sp.pt e) w = Z.periodN p d u) :
    Z.evB ℂ d c.probe z rfl w = Z.periodN _ d u := by
  subst p
  exact h

lemma on_tile [Algebra.Smooth k A] {a : ι → Axis A}
    (ax : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates k A t a) (hs : Etale.BettiStiff Z) (x : s.U) :
    ∃ (c : CoordinatePatch k t) (h : LocalBettiFrame c Z d n), s.see t x ∈ c.s ∧
      ∀ᶠ y in 𝓝 (x : V), ∀ u, R.view y u = h.read (s.see t y) u := by
  obtain ⟨c, h, z, hp, supply⟩ := around ax hs (s.a x)
    (LinearEquiv.ofBijective _ (readout_bijective (R.b x)))
  have zx : s.see t x = z := by
    change s.a x ∘ t = _
    rw [← hp]
    exact c.coord z.property
  refine ⟨c, h, zx.symm ▸ z.property, ?_⟩
  rw [← s.op.isOpenEmbedding_subtypeVal.map_nhds_eq x,
    eventually_map]
  let := s.op.locallyPathConnectedSpace
  obtain ⟨S, ⟨hS, path⟩, sub⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp (s.near x z hp)
  filter_upwards [hS] with y hy u
  obtain ⟨p, hpath⟩ := path.joinedIn x (mem_of_mem_nhds hS) y hy
  obtain ⟨w, hw, hwx⟩ := supply (R.view y u)
  have cont : Continuous (fun x : s.U => s.see t x) :=
    (continuousOn_of_forall_continuousAt (fun _ hx => (s.analytic hx).continuousAt)).domRestrict
  let q : C(I, c.s) :=
    ⟨fun i => ⟨_, (sub (hpath i)).1⟩, (cont.comp p.continuous).subtype_mk _⟩
  let z' : c.s := ⟨_, (sub hy).1⟩
  have lift i : c.probe (q i) = s.pt (p i) :=
    congrArg (fun g : A →ₐ[k] ℂ => Sp.pt g.toRingHom) (sub (hpath i)).2
  have h0 : q 0 = z :=
    Subtype.ext ((congrArg (fun y : s.U => s.see t y) p.source).trans zx)
  have h1 : q 1 = z' :=
    Subtype.ext (congrArg (fun y : s.U => s.see t y) p.target)
  have e : (c.p z').toRingHom = s.g y :=
    congrArg (fun g : A →ₐ[k] ℂ => g.toRingHom) (sub hy).2
  have solid : Z.Stiff (SFT.anOver _) s.pt := hs.comp s.pt
  change _ = readout (R.b x) _ at hwx
  have match_y := period_cast z' e w u (by
    rw [← solid.trPath_ev' ℂ d p _ q lift h0 h1
      (e₀ := congrArg (fun g : A →ₐ[k] ℂ => Sp.pt g.toRingHom) hp)]
    exact (congrArg _ hwx).trans ((R.tr solid p _).trans (R.is_view _ _)))
  change _ = h.read z' u
  rw [h.read_eq, ← match_y, hw]

open FilteredBundleTheory

/-- Analytic horizontally marked sections along any test family, and
their derivatives via algebraic Katz. -/
public theorem diff [BettiMarkingLaws] [CohomologyFiberLaws] [Betti.AnRegular]
    [Algebra.Smooth k A] [IsRegularRing A]
    {J : Type} [SmallCategory J] (W : Cell J) (F : J ⥤ SNC A)
    (e : Z ≅ inside (W.map F))
    {a : ι → Axis A} (ax : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates k A t a)
    {x} (hx : x ∈ s.U) (u) :
    AnalyticAt ℂ (fun y => R.view y (enter _ e d u)) x ∧
      ∀ v, fderiv ℂ (fun y => R.view y (enter _ e d u)) x v =
        ∑ i, fderiv ℂ (s.see t) x v i • R.view x (enter _ e d (Log.op W F (a i) d u)) := by
  obtain ⟨c, h, hz, eq⟩ := R.on_tile ax (BettiMarkingLaws.solid ⟨_, ⟨e.symm⟩⟩) ⟨x, hx⟩
  let f z := h.read z (enter _ e d u)
  have same : (fun y => R.view y (enter _ e d u)) =ᶠ[𝓝 x] f ∘ s.see t :=
    eq.mono fun _ hw => hw _
  obtain ⟨hol, der⟩ := h.differentiates W F e ax hz u
  change AnalyticAt ℂ f (s.see t x) at hol
  refine ⟨(hol.comp (s.analytic hx)).congr same.symm, fun v => ?_⟩
  rw [same.fderiv_eq, fderiv_comp _ hol.differentiableAt (s.analytic hx).differentiableAt]
  simp only [eq.self_of_nhds]
  exact der _

end FlatBettiFrame
end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.PeriodDerivatives
