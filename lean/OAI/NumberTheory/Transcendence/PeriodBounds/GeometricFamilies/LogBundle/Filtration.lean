module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Bundle
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.HodgeCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.LogBundle.Construction
import OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import all OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms.Comparison

-- Reuse hidden steps (preimage of the span, span computations etc.)

/-!
# FamilyCalibration of the algebraic Hodge filtration

The log cut blade recovers the F filtration on every fiber, by
period comparison. In particular independent of compactification.
Compatibility with projectors.

Uses and adapts earlier material in the project throughout.
In particular LogForms, IteratedPeriods and Marked.Calibration.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredBundleTheory
open AlgebraicGeometry CategoryTheory Cell Geo
open OAI.NumberTheory.Transcendence.PeriodRelations Marked LogCharts LogRecipe
open OAI.NumberTheory.Transcendence.IteratedPeriods LogForms OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
open Function Module

attribute [local irreducible] coh cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

variable {A : Type} [CommRing A]

section
variable {X : Cell (SNC A)} {Z : Cell (SchFT A)}
variable (e : Z ≅ inside X) (i p : ℤ)

public lemma enter_bijective [Algebra ℚ A] [IsRegularRing A] :
    Bijective (enter X e i) :=
  (Cx.iso_qiso (pullIso (Geo.N A) e) i).comp (qiso_restrict X i)

lemma blade_split [Algebra ℚ A] [IsRegularRing A] (h : FilteredBundle X) :
    ∃ g, g ∘ₗ (enter X e i ∘ₗ inc X p i) = LinearMap.id := by
  let q := LinearEquiv.ofBijective _ (enter_bijective e i)
  obtain ⟨k, hk⟩ := h.split p i
  exact ⟨k ∘ₗ q.symm.toLinearMap, LinearMap.ext fun x =>
    (congrArg k (q.symm_apply_apply _)).trans (LinearMap.congr_fun hk x)⟩

/-! ## Fiber formula -/

lemma model_fiber (t : A →+* ℂ) :
    ∃ f : Along (inside (outer X t)) Z (Sp.map t),
      f.IsCart ∧ ∀ x, (inside (outer X t)).fromN i (f.pullN i (enter X e i x)) =
        (outer X t).fromLog i ((LogRecipe.base X t).H i x) := by
  let u := (Along.vert e.inv).cast Sp.map_id.symm
  have c : u.IsCart := (Along.isCart_vert _).cast _
  let y := LogRecipe.fiber X t
  have h : Sp.map t ≫ Sp.map (.id _) = Sp.map t := by rw [Sp.map_id, Category.comp_id]
  refine ⟨y.π.comp' u _ h, y.cart.comp' c _ h, fun x => ?_⟩
  rw [Along.pullN_comp']
  have hu : u.pullN i (enter X e i x) = restrictClass X x := by
    unfold u
    rw [Along.pullN_vert]
    exact (pullN_comp e.inv e.hom _).symm.trans (by rw [e.inv_hom_id, pullN_id]; rfl)
  rw [hu]
  exact eval_log X t x

public lemma blade_span [Mixed] (s : FilteredBundle X) (t : A →+* ℂ) :
    (blade X e i p).spanMap (Z.periodN t i) = CohomologyFiber.F Z (Sp.pt t) i p := by
  let Y := outer X t
  obtain ⟨f, c, r⟩ := model_fiber e i t
  have a := hol_pt_comp (RingHom.id_comp t)
  let g := c.pullBEquiv ℂ i a
  let per := (inside Y).period (.id ℂ) i
  have bij : Bijective per :=
    (IsBC.iff_bijective_id _).mp (isBC_period ..)
  let j := LinearEquiv.ofBijective per bij
  let k := j.trans g.symm
  let d := Y.fromLog i ∘ₗ inc Y p i
  rw [blade, span_range _ (k.toLinearMap ∘ₗ d) (s.filtered t p i)]
  · ext x
    obtain ⟨y, rfl⟩ := k.surjective x
    rw [← (CohomologyFiber.field c a i p _).2]
    change (∃ z, k (d z) = k y) ↔ g (g.symm (per y)) ∈ _
    rw [g.apply_symm_apply, period_mem_F_iff]
    exact (exists_congr fun _ => k.injective.eq_iff).trans
      (Y.sn_mem_FD (.id ℂ) i p y).symm
  · intro x
    change g.symm (per (Y.fromLog i (inc Y p i _))) =
      Z.periodN t i (enter X e i (inc X p i x))
    rw [g.symm_apply_eq, show ⇑g = f.pullB ℂ i a from rfl,
      ← period_along, periodN_field, r, s.square]

end

/-! ## Independence at a generic point -/

-- From IteratedPeriods.DeRhamBundles, hidden there.
lemma detect {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module ℂ N] [Module.Flat A M]
    {σ : A →+* ℂ} (inj : Function.Injective σ) {f : M → N}
    (bc : IsBC σ f) : Function.Injective f := by
  let := σ.toAlgebra
  have : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).mpr inj
  intro a b h
  apply Module.Flat.tensorProduct_mk_injective A M ℂ
  apply bc.equiv.injective
  simpa only [TensorProduct.mk_apply, IsBC.equiv_apply] using h

open MarkedSystems
section
variable [Mixed] [LogFam.EvalFacts] [Betti.StiffGeometry]

variable {H : Hall} {Z : Cell (SchFT H.A)}

lemma preimage {X : Cell (SNC H.A)} (e : Z ≅ inside X)
    (i p : ℤ) {t : H.A →+* ℂ} (h : Function.Injective t) :
    (CohomologyFiber.F Z (Sp.pt t) i p).comap (Z.periodN t i) = blade X e i p := by
  have := IsRegularRing.of_smooth H.E H.A
  have s := filteredBundle_of_smooth X (algebraMap H.E ℂ)
  have b : DRCoho Z i :=
    drcoho_compatible (algebraMap H.E ℂ) ⟨_, ⟨e.symm⟩⟩ _
  have := b.projective
  have bc := b.period_bc t
  obtain ⟨g, hg⟩ := blade_split e i p s
  rw [← blade_span e _ _ s]
  exact preimage_range bc (detect h bc) _ g fun x =>
    congrArg _ (LinearMap.congr_fun hg x)

lemma independent (X Y : Cell (SNC H.A))
    (e : Z ≅ inside X) (e' : Z ≅ inside Y) (i p : ℤ) :
    blade X e i p = blade Y e' i p := by
  obtain ⟨s, h⟩ := H.dense_loc_injective.nonempty
  change Function.Injective (H.eval s) at h
  rw [← preimage e _ _ h, ← preimage e' _ _ h]

/-! ## Change of model -/

lemma change_model {X Y : Cell (SNC H.A)} (u : Y ⟶ X)
    [IsIso (mapMap (SnPair.openF _) u)] :
    (pull (Log H.A) u).Qiso ∧ ∀ p, (pull (LogF H.A p) u).Qiso := by
  have := IsRegularRing.of_smooth H.E H.A
  let e := asIso (mapMap (SnPair.openF _) u)
  let j := Iso.refl (inside Y)
  have sq (i : ℤ) (x) :
      enter Y j i ((pull (Log H.A) u).H i x) = enter X e i x := by
    unfold enter
    rw [LinearMap.comp_apply, show j.hom = 𝟙 _ from rfl, pullN_id]
    exact Cx.square_H_apply (cohAlong_naturality _ (LogOpen _) u).symm x
  constructor
  · intro i
    rw [← Bijective.of_comp_iff' (enter_bijective j i), show
      (enter Y j i) ∘ _ = (enter X e i) from funext (sq i)]
    exact enter_bijective e i
  intro p i
  let ax := enter X e i ∘ₗ inc X p i
  let ay := enter Y j i ∘ₗ inc Y p i
  have k (x) : ay ((pull (LogF H.A p) u).H i x) = ax x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sq]
    exact congrArg _ (Cx.square_H_apply (cohNat_naturality (Loginc _ p) u).symm x)
  obtain ⟨_, sx⟩ := blade_split e i p (filteredBundle_of_smooth X (algebraMap H.E ℂ))
  obtain ⟨_, sy⟩ := blade_split j i p (filteredBundle_of_smooth Y (algebraMap H.E ℂ))
  constructor
  · intro a b h
    have : Function.Injective ax :=
      LeftInverse.injective (LinearMap.congr_fun sx)
    exact this (by rw [← k, ← k, h])
  · intro y
    have : ax.range = ay.range := independent X Y e j i p
    obtain ⟨x, hx⟩ := this.ge (show ay y ∈ ay.range from ⟨_, rfl⟩)
    have : Function.Injective ay :=
      LeftInverse.injective (LinearMap.congr_fun sy)
    exact ⟨x, this ((k x).trans hx)⟩

end

/-! ## Projectors in frames -/

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

section
variable {Z : Cell (SchFT A)} {i : ℤ} {X : Cell (SNC A)}
  (e : Z ≅ inside X)
  {t : A →+* ℂ} {b : Basis n ℚ (Z.HB (Sp.pt t) ℚ i)}
  {d : Basis n A (Z.HN i)} {P : GL n ℂ}

public lemma period_coords (per : FitsPeriod _ b d P) (v : n → A) :
    readout b (P.val *ᵥ (t ∘ v)) = Z.periodN t i (d.equivFun.symm v) := by
  rw [Basis.equivFun_symm_apply, map_sum]
  simp_rw [LinearMap.map_smulₛₗ]
  exact (per.expresses.mulVec _).symm

omit [DecidableEq n] in
def place (d : Basis n A (Z.HN i)) (M : Matrix n n A) : (n → A) →ₗ[A] Z.HN i :=
  d.equivFun.symm.toLinearMap ∘ₗ M.mulVecLin

lemma realizes [Mixed] [Tagging] {m : MHS n}
    (per : FitsPeriod _ b d P) (hm : FitsMHS _ b m)
    (M : Matrix n n A) (a : ℤ) :
    m.F a = (P.val * M.map t).mulVecLin.range ↔
    CohomologyFiber.F Z (Sp.pt t) i a = (place d M).range.spanMap (Z.periodN t i) := by
  rw [span_range _ (readout b ∘ₗ (P.val * M.map t).mulVecLin) (vecBC t)]
  · rw [LinearMap.range_comp, (Tagging.fits_iff.mp hm).F]
    have h := readout_bijective b
    rw [← (Submodule.map_injective_of_injective h.injective).eq_iff,
      Submodule.map_comap_eq_of_surjective h.surjective]
  · intro v
    change readout b ((P.val * M.map t) *ᵥ _) = _
    rw [← mulVec_mulVec, ← show t ∘ (M *ᵥ v) = _ from funext (t.map_mulVec M v), period_coords per]
    rfl

-- Cf. IteratedPeriods.DeRhamBundles
lemma represents [Algebra ℚ A] [IsRegularRing A] (s : FilteredBundle X)
    (d : Basis n A (Z.HN i)) (p : ℤ) :
    ∃ M : Matrix n n A, IsIdempotentElem M ∧ blade X e i p = (place d M).range := by
  let f := enter X e i ∘ₗ inc X p i
  obtain ⟨g, hg⟩ := blade_split e i p s
  have h (x) : g (f x) = x := LinearMap.congr_fun hg x
  let l := d.equivFun
  let q := l.toLinearMap ∘ₗ f ∘ₗ g ∘ₗ l.symm.toLinearMap
  have k (x) : l.symm (q x) = f (g (l.symm x)) := l.symm_apply_apply _
  have qq : q ∘ₗ q = q := by
    refine LinearMap.ext fun x => l.symm.injective ?_
    rw [LinearMap.comp_apply, k, k, h]
  refine ⟨LinearMap.toMatrix' q, ?_, ?_⟩
  · unfold IsIdempotentElem
    rw [← LinearMap.toMatrix'_comp, qq]
  · have m : (LinearMap.toMatrix' q).mulVecLin = q := Matrix.toLin'_toMatrix' _
    rw [place, m]
    change f.range = _
    ext y
    change (∃ x, f x = y) ↔ ∃ x, l.symm (q x) = y
    simp_rw [k]
    exact ((LeftInverse.surjective h).comp l.symm.surjective).exists

/-- A projector in algebraic frame coordinates, computing F in every fiber. -/
public lemma visor [Mixed] [Tagging] [Algebra ℚ A] [IsRegularRing A] (s : FilteredBundle X)
    (e : Z ≅ inside X) (d : Basis n A (Z.HN i)) (p : ℤ) :
    ∃ M : Matrix n n A, IsIdempotentElem M ∧
      ∀ {t : A →+* ℂ} {b : Basis n ℚ (Z.HB (Sp.pt t) ℚ i)} {P : GL n ℂ} {m : MHS n},
        FitsPeriod _ b d P → FitsMHS _ b m →
          m.F p = (P.val * M.map t).mulVecLin.range := by
  obtain ⟨M, h, r⟩ := represents e s d p
  refine ⟨M, h, fun per hm => ?_⟩
  rw [realizes per hm, ← r, blade_span e _ _ s]

end

variable [Mixed] [LogFam.EvalFacts] [Betti.StiffGeometry] [Tagging]

section
variable {H : Hall} {Z : Cell (SchFT H.A)} {i : ℤ} {p : ℕ} [Fact p.Prime]
  {m : Marking H n Z i} {d : Basis n H.A (Z.HN i)} {P : Panel p H n}

public lemma panel_projector (hZ : Compatible Z) (h : m.DefinesPeriodFrame d P)
    (a : ℤ) : ∃ M, P.Projector a M := by
  obtain ⟨X, ⟨e⟩⟩ := hZ
  have := IsRegularRing.of_smooth H.E H.A
  obtain ⟨M, q, r⟩ := visor (filteredBundle_of_smooth X (algebraMap H.E ℂ)) e.symm d a
  exact ⟨M, q, fun s => r (h.period s) (h.mhs s)⟩

lemma recognition (h : m.DefinesPeriodFrame d P)
    (X : Cell (SNC H.A)) (e : Z ≅ inside X)
    {a : ℤ} {M : Matrix n n H.A} (r : P.Projector a M) :
    (blade X e i a).map d.equivFun.toLinearMap = M.mulVecLin.range := by
  obtain ⟨s, j⟩ := H.dense_loc_injective.nonempty
  change Function.Injective (H.eval s) at j
  have b : DRCoho Z i :=
    drcoho_compatible (algebraMap H.E ℂ) ⟨_, ⟨e.symm⟩⟩ _
  have := b.projective
  have bc := b.period_bc (H.eval s)
  have k : blade X e i a = (place d M).range := by
    rw [← preimage e _ _ j,
      (realizes (t := H.eval s) (h.period s) (h.mhs s) M a).mp (r.flag s)]
    refine preimage_range bc (detect j bc) _ d.equivFun.toLinearMap (fun x => ?_)
    change d.equivFun.symm (M *ᵥ d.equivFun (d.equivFun.symm (M *ᵥ x))) = _
    rw [d.equivFun.apply_symm_apply, mulVec_mulVec, r.idem.eq]
    rfl
  rw [k, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext fun x => d.equivFun.apply_symm_apply _)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredBundleTheory

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open FilteredBundleTheory Geo

public theorem LogBundleLaws.of_prerequisites [Mixed] [LogFam.EvalFacts] [Betti.StiffGeometry] [Tagging] :
    LogBundleLaws where
  settled := FilteredBundleTheory.settled
  pulled X _ _ _ _ _ U _ g := FilteredBundleTheory.pulled X U g
  regular X := FilteredBundleTheory.regular X
  restricts {H} _ _ e i :=
    have := IsRegularRing.of_smooth H.E H.A
    enter_bijective e i
  restrictionSquare X _ _ t := logsOpen_base _ t X
  independence X Y _ := independent X Y
  changeModel u := change_model u
  recognition := FilteredBundleTheory.recognition

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
