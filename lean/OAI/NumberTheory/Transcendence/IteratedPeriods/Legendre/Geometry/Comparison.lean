module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Charts
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinBundle
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreMarkings
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Cubic
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.Localization.NumDen

/-!
# Comparison of Legendre charts

Over the generic point an algebraic change of frame relates geometric
periods to explicit comparison matrices. Since the rational changes of
Betti marking form a countable set, a continuous choice on a connected
domain is constant. This removes the apparent poles of the frame change
and gives a global frame with the prescribed comparison germs and
connection matrix.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry

open Matrix Module
open Filter Topology
open scoped Matrix.Norms.Elementwise

abbrev k := FractionRing R
abbrev η := algebraMap R k
abbrev loc (x : line.domain) := x.val ()
abbrev MarkAt := F.Mark (Fin 2)

open AlgebraicGeometry Modularity

lemma loc_good (x : line.domain) : IsSmoothParameter (loc x) :=
  (good _).mp x.property

lemma gen_good : IsSmoothParameter (η t) := by
  have h := (unit.map η).ne_zero
  rwa [map_mul, map_sub, map_one, mul_ne_zero_iff, sub_ne_zero] at h

lemma lift_fraction {A : Type} [CommRing A] [IsDomain A]
    (g : A →+* ℂ) (hg : Function.Injective g) :
    ∃ s : FractionRing A →+* ℂ, s.comp (algebraMap A _) = g :=
  ⟨IsFractionRing.lift hg, RingHom.ext fun _ => IsFractionRing.lift_algebraMap (hg := hg) _⟩

lemma lift_gen (x : line.domain) (hx : Transcendental ℚ (loc x)) :
    ∃ s : k →+* ℂ, s.comp η = line.evaluate x := by
  have h := line.evaluate_injective (x := x) (algebraicIndependent_unique_type_iff.mpr hx)
  exact lift_fraction (line.evaluate x) h

lemma countable_bad : Set.Countable {z : ℂ | ¬ Transcendental ℚ z} := by
  simp only [Transcendental, not_not]
  exact Algebraic.countable _ _

lemma embedding : Nonempty (k →+* ℂ) := by
  obtain ⟨z,hz⟩ := (countable_bad.dense_compl ℝ).nonempty
  have hz : Transcendental ℚ z := of_not_not hz
  let x : line.domain := ⟨place z, line.mem_of_algebraicIndependent (algebraicIndependent_unique_type_iff.mpr hz)⟩
  exact ⟨(lift_gen x hz).choose⟩

local instance : CharZero k := embedding.some.charZero

abbrev S := short (η t) gen_good

def cart : SFT.Cart (Sp.map η) S.ellipticCurve.scheme E.scheme :=
  ((SFT.Cart.ofIso (shear η gen_good rfl).schemeIso).comp ⟨_, E.pullback η⟩).cast (CategoryTheory.Category.id_comp _)

abbrev f : S.cell.Along F.cell (Sp.map η) :=
  Cell.Along.singleCart cart

lemma cartesian : f.IsCart := Cell.Along.isCart_singleCart cart

variable (cal : CalibratedFamily F) (bun : DeRhamBundle F) (varies : Varies F (Fin 2))
  (m : ComparisonCharts)

local instance : IsPrincipalIdealRing R := by
  have : IsPrincipalIdealRing (MvPolynomial Unit ℚ) :=
    .of_surjective _ (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm.surjective
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers line.poly) R I]
  infer_instance

include cal in
lemma gen_reads {n : Type} [Fintype n] (e : F.Frame n) :
    ∃ d : Basis n k (S.cell.HD 1), ∀ i, d i = S.cell.fromN 1 (f.pullN 1 (e i)) := by
  classical
  let s := embedding.some
  let x := line.ofHom (s.comp η)
  have well := cal.well n
  obtain ⟨v,-⟩ := well.exists_integral e x
  obtain ⟨r,h⟩ := well.exists_reads f cartesian (line.evaluate_ofHom (s.comp η)).symm e v
  exact ⟨r.d,h.d⟩

include cal bun m in
lemma exists_frame : Nonempty Frame := by
  have := bun.finite
  have := bun.projective
  have : Module.Free R F.HN := inferInstance
  obtain ⟨d,-⟩ := m.pointwise.realize embedding.some gen_good
  obtain ⟨d₀,-⟩ := gen_reads cal (finBasis R F.HN)
  exact ⟨(finBasis R F.HN).reindex (d₀.indexEquiv d)⟩

abbrev Sq (A : Type) := Matrix (Fin 2) (Fin 2) A

/-- A matrix relating the family frame to explicit comparison in
all generic fibers. -/
def Transition (e : Frame) (T : Sq k) : Prop :=
  ∀ (x : line.domain) (s : k →+* ℂ), s.comp η = line.evaluate x →
    ∀ (v : MarkAt x) (M : Mat), IsComparisonMatrix (loc x) M →
      ∃ g, T.map s * M = (F.comparison e v).val * markingChangeMatrix g

include cal m in
lemma exists_transition [Geo.Comparison] (e : Frame) : ∃ T, Transition e T := by
  obtain ⟨d,hd,-⟩ := m.pointwise.realize embedding.some gen_good
  obtain ⟨d₀,hd₀⟩ := gen_reads cal e
  refine ⟨d₀.toMatrix d, fun x s hs v M hM => ?_⟩
  obtain ⟨d',hd',-,hm⟩ := m.pointwise.realize s gen_good
  have : d' = d := (hd _).mp ((hd' _).mpr rfl)
  subst d'
  have p : s (η t) = loc x := (DFunLike.congr_fun hs t).trans (line.evaluate_coordinate x ())
  obtain ⟨r,hr,rfl⟩ := (hm M).mp (by rw [p]; exact hM)
  have well := cal.well (Fin 2)
  obtain ⟨r',h⟩ := well.exists_reads f cartesian hs e v
  have hd' : r'.d = d₀ := DFunLike.ext _ _ fun i => (h.d i).trans (hd₀ i).symm
  have hp : r'.period = F.comparison e v :=
    congrArg (fun a => a.P) (well.arch cartesian h)
  let g : RationalMarkingChange := glBetween ℚ r.b r'.b
  refine ⟨g, ?_⟩
  rw [← hp, ← hd', ← hr, r.period_change r']
  rw [markingChangeMatrix, show g.val = r'.b.toMatrix r.b from glBetween_val _ _]
  rfl

/-! ## Removing apparent singularities -/

open Metric Set

lemma connected {x : ℂ} {r : ℝ} (hr : 0 < r) {A : Set ℂ} (h : A.Countable) :
    IsConnected (ball x r ∩ Aᶜ) := by
  let e : OpenPartialHomeomorph ℂ ℂ := .univBall x r
  have he : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have hb : range e = ball x r := by
    rw [← image_univ, ← he, e.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target _ hr
  rw [← hb, inter_comm, ← image_preimage_eq_inter_range, preimage_compl]
  exact ((h.preimage (injOn_univ.mp (he ▸ e.injOn))).isPathConnected_compl_of_one_lt_rank
    (by simp) |>.image (OpenPartialHomeomorph.continuous_univBall _ _)).isConnected

lemma countably_constant {D : Set ℂ} (hD : IsConnected D)
    (C : ℂ → Mat) (hc : ContinuousOn C D)
    (h : ∀ z ∈ D, ∃ g, C z = markingChangeMatrix g) :
    ∃ g, ∀ z ∈ D, C z = markingChangeMatrix g := by
  have : Countable (Sq ℚ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℚ))
  have : Countable RationalMarkingChange := Units.val_injective.countable
  have sub : C '' D ⊆ range markingChangeMatrix := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨g,hg⟩ := h z hz
    exact ⟨g,hg.symm⟩
  have ss := (countable_range markingChangeMatrix).isTotallyDisconnected _ sub (hD.2.image _ hc)
  obtain ⟨z,hz⟩ := hD.1
  obtain ⟨g,hg⟩ := h z hz
  exact ⟨g,fun w hw => (ss (mem_image_of_mem _ hw) (mem_image_of_mem _ hz)).trans hg⟩

open Classical in
def pt (z : ℂ) : line.domain :=
  if h : place z ∈ line.domain then ⟨_,h⟩ else line.rationalPoint

lemma pt_of {z} (h : place z ∈ line.domain) : pt z = ⟨_,h⟩ :=
  dite_eq_left h

abbrev dom := place ⁻¹' line.domain

lemma pt_loc (x : line.domain) : pt (loc x) = x :=
  pt_of (z := loc x) x.property

lemma continuous_place : Continuous place :=
  continuous_pi fun _ => continuous_id

lemma pt_cont : ContinuousOn pt dom := by
  apply IsInducing.subtypeVal.continuousOn_iff.mpr
  apply continuous_place.continuousOn.congr
  intro z hz
  rw [Function.comp_apply, pt_of (z := z) hz]

lemma eval_cont (a : R) : ContinuousOn (fun z => line.evaluate (pt z) a) dom :=
  (line.continuous_evaluate a).comp_continuousOn pt_cont

abbrev numerator := IsFractionRing.num R (K := k)
abbrev denominator (u : k) := (IsFractionRing.den R u).val

def evalFrac (x : line.domain) (u : k) : ℂ :=
  line.evaluate x (numerator u) / line.evaluate x (denominator u)

lemma evalFrac_generic (x : line.domain) (s : k →+* ℂ)
    (h : s.comp η = line.evaluate x) (u : k) :
    evalFrac x u = s u ∧ line.evaluate x (denominator u) ≠ 0 := by
  rw [evalFrac, ← h, RingHom.comp_apply, RingHom.comp_apply, ← map_div₀]
  constructor
  · rw [IsFractionRing.mk'_num_den']
  · exact (IsLocalization.map_units k (IsFractionRing.den R u)).map s |>.ne_zero

lemma inv_cont {D : Set ℂ} {C : ℂ → Mat} (h : ContinuousOn C D)
    (hc : ∀ z ∈ D, (C z).det ≠ 0) :
    ContinuousOn (fun z => (C z)⁻¹) D := by
  intro z hz
  refine ContinuousAt.comp_continuousWithinAt
    (continuousAt_matrix_inv _ ?_) (h _ hz)
  simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hc _ hz)

include varies in
lemma family_cont (e : Frame) {U} (s : Patch U) :
    ContinuousOn (familyC e s) (place ⁻¹' U) :=
  ((varies.frame e).analytic s).continuousOn.comp continuous_place.continuousOn (fun _ h => h)

lemma family_value (e : Frame) {U} (s : Patch U) {z} (hz : place z ∈ U) :
    familyC e s z = (F.comparison e (s.b ⟨_,hz⟩)).val :=
  congrArg Units.val (s.comparisonFamily_comparison e ⟨_,hz⟩)

variable {e : Frame} {T : Sq k}

include varies m in
/-- Extend through every point the relation to comparison.
On a small ball D choose branches of both systems. On its generic points L
we can numerically evaluate the matrix T to obtain the continuous
matrix A. Thus there is a unique rational marking change at every point
of L, continuous as a complex matrix, relating the two branches after
de Rham change by A. Thus the marking change is constant. So, using this
relation on all of D, we get a continuous GL-valued function Q there
agreeing with A on L. In particular the relation at center follows, by
continuity after clearing denominators. -/
lemma specialize (h : Transition e T) (x : line.domain) (v : MarkAt x) {M}
    (hM : IsComparisonMatrix (loc x) M) :
    ∃ g, ∀ i j (a b : R), η a = η b * T i j →
      line.evaluate x a = line.evaluate x b * ((F.comparison e v).val * markingChangeMatrix g * M⁻¹) i j := by
  obtain ⟨B,hx,rfl⟩ := m.through hM
  obtain ⟨U,hx',p,-,rfl⟩ := F.exists_patch x v
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp
    (B.isOpen.inter (p.isOpen.preimage continuous_place)) (loc x) ⟨hx,hx'⟩
  let D := ball (loc x) r
  have hxD : loc x ∈ D := mem_ball_self hr
  have Ddom : D ⊆ dom := fun _ hz => p.sub (sub hz).2

  let C := familyC e p
  have hc : ContinuousOn C D :=
    (family_cont varies e p).mono fun _ hz => (sub hz).2
  have hb : ContinuousOn B.comparisonMatrix D :=
    B.continuous.mono fun _ hz => (sub hz).1
  have bdet z (hz : z ∈ D) := (B.comparison z (sub hz).1).det
  have cdet z : (C z).det ≠ 0 := ((p.comparisonFamily e).comparison _).det_ne_zero

  let L := D ∩ {z | ¬ Transcendental ℚ z}ᶜ
  have lift {z} (hz : z ∈ L) : ∃ s : k →+* ℂ, s.comp η = line.evaluate (pt z) := by
    apply lift_gen
    rw [pt_of (Ddom hz.1)]
    exact of_not_not hz.2
  let A (z : ℂ) := T.map (evalFrac (pt z))
  have ae {z} (s : k →+* ℂ) (hs : s.comp η = line.evaluate (pt z)) : A z = T.map s := by
    ext i j
    exact (evalFrac_generic (pt z) s hs (T i j)).1
  have ha : ContinuousOn A L :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      ContinuousOn.div
        ((eval_cont (numerator (T i j))).mono fun _ hz => Ddom hz.1)
        ((eval_cont (denominator (T i j))).mono fun _ hz => Ddom hz.1)
        (fun z hz => (evalFrac_generic (pt z) _ (lift hz).choose_spec (T i j)).2)

  obtain ⟨g,hg⟩ := countably_constant (D := L) (connected hr countable_bad)
    (fun z => (C z)⁻¹ * (A z * B.comparisonMatrix z))
    (((inv_cont hc fun z _ => cdet z).mono inter_subset_left).mul (ha.mul (hb.mono inter_subset_left)))
    (by
      intro z hz
      obtain ⟨s,hs⟩ := lift hz
      rw [ae s hs]
      have hh := h _ s hs
      rw [pt_of (z := z) (Ddom hz.1)] at hh
      have hz' := (sub hz.1).2
      obtain ⟨g,hg⟩ := hh (p.b ⟨_,hz'⟩) _ (B.comparison _ (sub hz.1).1)
      exact ⟨g, by rw [hg, ← family_value, nonsing_inv_mul_cancel_left _ _ (cdet z).isUnit]⟩)
  let Q z := C z * markingChangeMatrix g * (B.comparisonMatrix z)⁻¹
  have hq : ContinuousOn Q D :=
    (hc.mul continuousOn_const).mul (inv_cont hb bdet)
  have qa z (hz : z ∈ L) : Q z = A z := by
    dsimp only [Q]
    rw [← hg z hz, mul_nonsing_inv_cancel_left _ _ (cdet z).isUnit,
      mul_nonsing_inv_cancel_right _ _ (bdet z hz.1).isUnit]

  refine ⟨g, fun i j a b he => ?_⟩
  have E : EqOn (fun z => line.evaluate (pt z) a) (fun z => line.evaluate (pt z) b * Q z i j) L := by
    intro z hz
    obtain ⟨s,hs⟩ := lift hz
    dsimp only
    rw [qa z hz, ae s hs, ← hs, RingHom.comp_apply, he, map_mul]
    rfl
  have := E.of_subset_closure ((eval_cont a).mono Ddom)
    (((eval_cont b).mono Ddom).mul (continuousOn_pi.mp (continuousOn_pi.mp hq i) j))
    inter_subset_left
    ((countable_bad.dense_compl ℝ).open_subset_closure_inter isOpen_ball)
    hxD
  dsimp only [Q,C] at this
  rwa [pt_loc, family_value e p (z := loc x) hx'] at this

lemma unit_of_test {a : R} (h : ∀ x, IsUnit (line.evaluate x a)) : IsUnit a := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ hn
  have e : Ideal.Quotient.mk m a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.mem_span_singleton_self a))
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  have := Algebra.IsAlgebraic.of_finite ℚ (R ⧸ m)
  let g : (R ⧸ m) →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply (h (line.ofHom (g.toRingHom.comp (Ideal.Quotient.mk m)))).ne_zero
  rw [line.evaluate_ofHom, RingHom.comp_apply, e, map_zero]

include cal varies m in
lemma regular (h : Transition e T) (i j) : ∃ a, η a = T i j := by
  suffices IsUnit (denominator (T i j)) from IsFractionRing.isInteger_of_isUnit_den this
  refine unit_of_test fun x => isUnit_iff_ne_zero.mpr fun hx => ?_
  obtain ⟨v,-⟩ := (cal.well _).exists_integral e x
  obtain ⟨M,hM⟩ := m.pointwise.nonempty (loc_good x)
  obtain ⟨g,hg⟩ := specialize varies m h x v hM
  let a := numerator (T i j)
  let b := denominator (T i j)
  have hb : η b ≠ 0 := (IsLocalization.map_units k (IsFractionRing.den R (T i j))).ne_zero
  have he := hg i j a b (by rw [mul_comm, ← div_eq_iff hb]; exact IsFractionRing.mk'_num_den' ..)
  have cop : IsCoprime a b := (IsFractionRing.num_den_reduced ..).isCoprime
  have cp := cop.map (line.evaluate x)
  rw [he, hx, zero_mul] at cp
  simp at cp

def Matches (e : Frame) (A : Sq R) : Prop :=
  ∀ (x : line.domain) (v : MarkAt x) {M}, IsComparisonMatrix (loc x) M →
    ∃ g, A.map (line.evaluate x) * M = (F.comparison e v).val * markingChangeMatrix g

include cal varies m in
lemma lifted (h : Transition e T) : ∃ A, Matches e A := by
  choose a ha using regular cal varies m h
  let A : Sq R := of a
  refine ⟨A, fun x v M hM => ?_⟩
  obtain ⟨g,hg⟩ := specialize varies m h x v hM
  have hA : A.map (line.evaluate x) = (F.comparison e v).val * markingChangeMatrix g * M⁻¹ := by
    ext i j
    simpa using hg i j (A i j) 1 (by rw [map_one, one_mul]; exact ha i j)
  exact ⟨g, by rw [hA, nonsing_inv_mul_cancel_right _ _ hM.det.isUnit]⟩

include cal m in
lemma matches_unit {A} (h : Matches e A) : IsUnit A := by
  rw [isUnit_iff_isUnit_det]
  refine unit_of_test fun x => ?_
  rw [RingHom.map_det, ← isUnit_iff_isUnit_det]
  obtain ⟨v,-⟩ := (cal.well _).exists_integral e x
  obtain ⟨M,hM⟩ := m.pointwise.nonempty (loc_good x)
  obtain ⟨g,hg⟩ := h x v hM
  refine isUnit_of_mul_isUnit_left (y := M) ?_
  exact hg.symm ▸ (F.comparison e v).isUnit.mul (g.isUnit.map (algebraMap ℚ ℂ).mapMatrix)

/-! ## Frame change -/

lemma shift {D : Type} [CommRing D] {W : Type*} [AddCommGroup W] [Module D W]
    (b : Basis (Fin 2) D W) {A : Sq D} (h : IsUnit A) :
    ∃ b' : Basis (Fin 2) D W, b.toMatrix b' = A := by
  let f := LinearMap.GeneralLinearGroup.toLinearEquiv (h.map (toLinAlgEquiv b)).unit
  refine ⟨b.map f, ?_⟩
  calc
    _ = LinearMap.toMatrix b b (toLin b b A) := by
      ext i j
      rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]; rfl
    _ = _ := LinearMap.toMatrix_toLin ..

include cal in
lemma expresses (e : Frame) {x} (v : MarkAt x) :
    Expresses (F.comparison e v).val (fun j => F.castB x (v j)) (fun i => F.period x (e i)) :=
  ⟨((cal.well _).displays _ _ _).mpr rfl⟩

include cal bun in
lemma change_frame (e e' : Frame) {x} (v v' : MarkAt x) :
    (F.comparison e v).val * (v.toMatrix v').map (algebraMap ℚ ℂ) =
      (e.toMatrix e').map (line.evaluate x) * (F.comparison e' v').val := by
  let cast : F.HB x ℚ →ₛₗ[algebraMap ℚ ℂ] F.HB x ℂ :=
    { F.castB x with
      map_smul' := fun c y => by rw [algebraMap_smul]; exact map_smul (F.castB x) c y }
  have cl := (Expresses.basis v v').mapₛₗ cast
  have dl := (Expresses.basis e e').mapₛₗ (F.period x)
  exact (expresses cal e' v').square (expresses cal e v) cl dl
    (e.formsBasis.map_bc (bun.per x)).linearIndependent

def Full (e : Frame) : Prop :=
  ∀ (x : line.domain) (M : Mat), IsComparisonMatrix (loc x) M ↔ ∃ v : MarkAt x, (F.comparison e v).val = M

include cal bun m in
lemma full_of_surj (e : Frame)
    (h : ∀ (x : line.domain) (M : Mat), IsComparisonMatrix (loc x) M → ∃ v : MarkAt x, (F.comparison e v).val = M) :
    Full e := by
  refine fun x M => ⟨h x M, ?_⟩
  rintro ⟨v,rfl⟩
  obtain ⟨M,hM⟩ := m.pointwise.nonempty (loc_good x)
  obtain ⟨w,rfl⟩ := h x M hM
  have := m.pointwise.mul_marking hM (glBetween ℚ v w)
  rw [markingChangeMatrix, glBetween_val, change_frame cal bun e e w v] at this
  simpa using this

include cal bun varies m in
lemma exists_full [Geo.Comparison] : ∃ e, Full e := by
  obtain ⟨e⟩ := exists_frame cal bun m
  obtain ⟨T,h⟩ := exists_transition cal m e
  obtain ⟨A,h⟩ := lifted cal varies m h
  have unit := matches_unit cal m h
  obtain ⟨e',he⟩ := shift e unit
  refine ⟨e', full_of_surj cal bun m e' fun x M hM => ?_⟩
  obtain ⟨v,-⟩ := (cal.well _).exists_integral e x
  obtain ⟨g,hg⟩ := h x v hM
  obtain ⟨v',hv⟩ := shift v g.isUnit
  refine ⟨v',(unit.map (line.evaluate x).mapMatrix).mul_left_cancel ?_⟩
  rw [RingHom.mapMatrix_apply, hg, markingChangeMatrix, ← hv, change_frame cal bun e e' v v', he]

/-! ## Germs -/

include varies in
lemma to_branch (h : Full e) {U} (p : Patch U) :
    ∃ B : ComparisonBranch, B.dom = place ⁻¹' U ∧ B.comparisonMatrix = familyC e p := by
  refine ⟨⟨_,_,p.isOpen.preimage continuous_place, family_cont varies e p, ?_⟩, rfl, rfl⟩
  intro z hz
  exact (h _ _).mpr ⟨p.b ⟨_,hz⟩, (family_value e p hz).symm⟩

include m in
lemma unique (B B' : ComparisonBranch) (z) (hz : z ∈ B.dom) (hz' : z ∈ B'.dom)
    (h : B.comparisonMatrix z = B'.comparisonMatrix z) : B.comparisonMatrix =ᶠ[𝓝 z] B'.comparisonMatrix := by
  obtain ⟨g,hg⟩ := m.eventually_comparison_eq_mul B B' hz hz'
  have one : markingChangeMatrix g = 1 :=
    ((isUnit_iff_isUnit_det _).mpr (B.comparison _ hz).det.isUnit).mul_left_cancel (by
      rw [← hg.self_of_nhds, mul_one]; exact h.symm)
  exact hg.mono fun y hy => by rw [hy, one, mul_one]

include varies m in
lemma to_patch (h : Full e) (B : ComparisonBranch) (z) (hz : z ∈ B.dom) :
    ∃ U, place z ∈ U ∧ ∃ p : Patch U, B.comparisonMatrix =ᶠ[𝓝 z] familyC e p := by
  let x : line.domain := ⟨_, (good z).mpr (B.good hz)⟩
  obtain ⟨v,hv⟩ := (h x _).mp (B.comparison z hz)
  obtain ⟨U,hx,p,-,rfl⟩ := F.exists_patch x v
  obtain ⟨B',hd,hp⟩ := to_branch varies h p
  refine ⟨U,hx,p,?_⟩
  rw [← hp]
  exact unique m B B' z hz (by rw [hd]; exact hx) (by
    rw [hp, family_value e p (z := z) hx]
    exact hv.symm)

/-! ## Connection -/

include m in
lemma explicit_ode (B : ComparisonBranch) (z) (hz : z ∈ B.dom) :
    HasDerivAt B.comparisonMatrix (-(connectionAt z * B.comparisonMatrix z)) z := by
  let a (z : ℂ) := (z * (z-1))⁻¹
  have ha : DifferentiableAt ℂ a z :=
    (differentiableAt_id.mul (differentiableAt_id.sub_const _)).inv (B.good hz).ne
  have db : HasDerivAt parameterCoordinates ![1,deriv a z] z := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact hasDerivAt_id _
    · exact ha.hasDerivAt
  suffices HorizontalAt B.comparisonMatrix z by
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => this i j
  intro i j
  obtain ⟨g,hg,eq⟩ := (m.horizontal B).deriv (parameterCoordinates z) ⟨z,hz,rfl⟩ i j
  have hd := (hg.comp_hasDerivWithinAt z (db.hasDerivWithinAt (s := B.dom))
    (fun y hy => ⟨y,hy,rfl⟩)).hasDerivAt (B.isOpen.mem_nhds hz)
  have h1 : B.chart.connectionMatrix (parameterCoordinates z) (1 : Fin 2) = 0 := by
    change (0 : Matrix (Fin 2) (Fin 2) _).map _ = _
    ext; simp
  rw [eq, Fin.sum_univ_two, h1, zero_mul, Matrix.zero_apply, zero_mul, add_zero,
    Matrix.cons_val_zero, mul_one] at hd
  exact hd

include cal varies m in
lemma connection (h : Full e) (x : line.domain) :
    connectionAt (x.val ()) = (F.connection e ()).map (line.evaluate x) := by
  obtain ⟨v,-⟩ := (cal.well _).exists_integral e x
  obtain ⟨U,hx,p,-,rfl⟩ := F.exists_patch x v
  obtain ⟨B,hd,hp⟩ := to_branch varies h p
  let z := loc x
  have hz : z ∈ B.dom := by rw [hd]; exact hx
  have h1 := explicit_ode m B z hz
  rw [hp, family_value e p (z := z) hx] at h1
  have hplace : HasDerivAt place (place 1) z :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_id _
  have frame := varies.frame e
  have h2 := (frame.analytic p (place z) hx).differentiableAt.hasFDerivAt.comp_hasDerivAt z hplace
  have he := (h1.unique h2).trans (frame.isConn p ⟨place z,hx⟩ (place 1))
  rw [Fintype.sum_unique, show place 1 () = 1 from rfl, one_smul] at he
  exact (F.comparison e (p.b ⟨place z,hx⟩)).isUnit.mul_right_cancel (neg_injective he)

public theorem CalibrationDictionary.of_prerequisites [Geo.Comparison]
    (cal : FamilyCalibration) (bun : GaussManinTheory) (vr : FamilyVariation)
    (m : ComparisonCharts) : CalibrationDictionary := by
  have c := cal F
  have v := vr F (Fin 2)
  obtain ⟨e,h⟩ := exists_full c (bun F).toDeRhamBundle v m
  exact ⟨m,c,v,e,to_branch v h,to_patch v m h,connection c v m h⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry
