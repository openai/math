module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin.Comparison
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin.Coordinates
import OAI.NumberTheory.Transcendence.IteratedPeriods.FlatBettiFrames
import OAI.Analysis.MultivariableLinearODE
import OAI.NumberTheory.Transcendence.IteratedPeriods.EtaleDiskConnection
import OAI.NumberTheory.Transcendence.IteratedPeriods.EtaleDiskTransport
import OAI.Analysis.ODE.Linear

/-!
# Horizontality from the Katz operators

The one-dimensional equations propagate equality with a flat Betti section.
Combining the coordinate directions gives a horizontal analytic comparison family.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin

open Filter _root_.Topology
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.IteratedPeriods FieldDifferentials
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber

variable {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
  {ι : Type} [Fintype ι] {t : ι → A}
  {n : Type} [DecidableEq n] [Fintype n]
  {Z Y : Cell (SchFT A)} {d : ℤ}

open Cell

section ConjugateComparison

-- Compare `G.Residue` (even descends through residue fields with Betti compatibility).
-- Here a simple application of base change.
lemma across [Geo.Comparison] (σ : Groups.GalC)
    {W : Cell (SchFT ℂ)}
    (x : Marked.Fiber W σ.toRingHom)
    (r : W.Frames (.id ℂ) d n) (s : x.cell.Frames (.id ℂ) d n)
    (de : ∀ j, x.π.pullD d (r.d j) = s.d j) :
    CellComparison σ (r.arch ⊤) s.period := by
  have h : (RingHom.id ℂ).comp σ.toRingHom = σ.toRingHom := rfl
  let e := x.cart.pullBEquiv ℚ d (Geo.hol_pt_comp h)
  let q : W.Frames σ.toRingHom d n := ⟨s.b.map e.symm, r.d⟩
  have eq : q.along x.cart h = s := by
    refine Frames.ext ?_ ?_
    · ext j
      rw [Frames.along_b]
      change e ((s.b.map e.symm) j) = _
      rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    · ext j
      rw [Frames.along_d]
      exact de j
  rw [← eq, Frames.along_period]
  exact .cell r q rfl rfl

lemma Framed.conjugate [Geo.Comparison] {p q : A →+* ℂ}
    (σ : Groups.GalC) (eq : σ.toRingHom.comp p = q)
    {f : Y ⟶ Z} {e : n → Y.HN d} {b b'} {X X' : HodgeSystem n}
    (h : Framed f e p b X)
    (h' : Framed f e q b' X') :
    ConjugateComparison CellComparison σ X X'.P := by
  subst q
  obtain ⟨x, y, r, rfl, -, -, eq⟩ := h
  obtain ⟨x', y', h'⟩ := h'
  rw [← x.comp'_lift x' σ.toRingHom rfl, ← y.comp'_lift y' σ.toRingHom rfl] at h'
  obtain ⟨s, rfl, -, inj, eq'⟩ := h'
  let u := x.lift x' σ.toRingHom rfl
  let v := y.lift y' σ.toRingHom rfl
  refine .input (across σ u r s fun j => inj ?_)
  rw [eq', Marked.Fiber.comp'_map, (v.comm u _).pullD, eq]
  exact y.pullD_evalN v _

end ConjugateComparison

section Moving
variable [Geo.Comparison]

lemma Framed.iff {p : A →+* ℂ} {X : HodgeSystem n} {f : Y ⟶ Z} {e : n → Y.HN d} {b}
    (h : Framed f e p b X) (j : n) (v : n → ℂ) :
    ∑ k, v k • Y.periodN p d (e k) =
        pullB (Sp.pt p) ℂ d f (Z.castB _ _ ℚ ℂ (b j)) ↔
      v = X.P.val.col j := by
  obtain ⟨x, y, r, rfl, hb, inj, eq⟩ := h
  let s := RingHom.id ℂ
  let g := pullB (Sp.pt s) ℂ d (y.map x f)
  have hg : Function.Injective g :=
    (IsBC.map_injective_iff (Frames.PeriodBC.bc x.cell s d) (Frames.PeriodBC.bc y.cell s d)
      (a' := g) (fun a => (period_pullD s d _ a).symm)).mpr inj
  let pt : (Sp.map p).pt (Sp.pt s) = Sp.pt p := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have hd (k) : y.π.pullB ℂ d pt (Y.periodN _ d (e k)) = g (r.dc k) := by
    rw [Along.pullB_periodN_complex]
    change y.cell.period _ d (y.evalN d (e k)) = _
    rw [← eq, period_pullD]
    rfl
  rw [← (y.cart.bijective_pullB ℂ d pt).injective.eq_iff, ← (y.comm x f).pullB ℂ d pt]
  simp_rw [map_sum, map_smul, hd, ← map_smul g, ← map_sum g]
  have db : x.π.pullB ℂ d pt (Z.castB _ _ ℚ ℂ (b j)) = r.D (r.period.val.col j) := by
    refine Eq.trans ?_ (r.expresses_period.eq j)
    rw [Frames.bc, hb, castB_apply, castB_apply, Along.postS_pullB]
  rw [db]
  exact hg.eq_iff.trans r.bijective_D.injective.eq_iff

@[expose] public def ConnectionEquation (c : CoordinatePatch K t) (e : n → Y.HN d)
    (b : Y.probeB c.probe ℂ d) (z : c.s) (v : n → ℂ) : Prop :=
  ∑ k, v k • Y.periodN (c.p z).toRingHom d (e k) = Y.evB ℂ d c.probe z rfl b

/-- A column function v on the patch compares the de Rham sections e
to a flat Betti section. -/
def Reads (c : CoordinatePatch K t) (e : n → Y.HN d) (v : (ι → ℂ) → n → ℂ) : Prop :=
  ∃ b, ∀ z u, ConnectionEquation c e b z u ↔ u = v z

lemma reads {c : CoordinatePatch K t} {X : c.s → HodgeSystem n} {f : Y ⟶ Z}
    {e : n → Y.HN d} {b : n → Z.probeB c.probe ℚ d}
    (h : ∀ z, Framed f e (c.p z).toRingHom
      (fun j => Z.evB ℚ d c.probe z rfl (b j)) (X z))
    (j : n) (v : (ι → ℂ) → n → ℂ) (hv : ∀ z : c.s, v z = (X z).P.val.col j) :
    Reads c e v := by
  refine ⟨pullS _ ℂ d f (Z.postS _ d (algebraMap ℚ ℂ).toAddMonoidHom (b j)), fun z u => ?_⟩
  rw [ConnectionEquation, ← pullS_evB, ← postS_evB, hv z]
  exact (h z).iff j u

end Moving

variable {c : CoordinatePatch K t} {v : (ι → ℂ) → n → ℂ}

omit [DecidableEq n] in
lemma ConnectionEquation.move {e : n → Y.HN d} (b) (st : Stable Y d c.probe)
    {D : Type} [TopologicalSpace D] [ContractibleSpace D] (f : C(D, c.s))
    (u : D → n → ℂ)
    (x : Y.probeB (c.probe.comp f) ℂ d)
    (hx : ∀ w, Y.evB ℂ d (c.probe.comp f) w rfl x =
      ∑ k, u w k • Y.periodN (c.p (f w)).toRingHom d (e k))
    (z w : D) :
    ConnectionEquation c e b (f z) (u z) → ConnectionEquation c e b (f w) (u w) := by
  let y := Y.resB ℂ d (c.probe.comp f) c.probe f (fun _ => rfl) b
  have eq (a) : Y.evB ℂ d (c.probe.comp f) a rfl x =
      Y.evB ℂ d (c.probe.comp f) a rfl y ↔ ConnectionEquation c e b (f a) (u a) := by
    rw [ConnectionEquation, hx, evB_resB]
    rfl
  exact fun hz => (eq w).mp (st f z w x y ((eq z).mpr hz))

section Derivatives

open TopologicalSpace Metric Function

variable [Geo.Comparison] [Betti.AnRegular]
    {a : ι → Axis A}
    (ax : AxisCoordinates K A t a)
    {J : Type} [SmallCategory J] {W : Cell J} {F : J ⥤ SchFT A}
    (smooth : ∀ j, Smooth (F.obj j).π)
    (stability : Stable (W.map F) d c.probe)
    {e : n → (W.map F).HN d} {m : ι → Matrix n n A}
    (coeff : ∀ i j, (a i).op W F d (e j) = ∑ k, m i k j • e k)

include ax smooth stability coeff

omit [DecidableEq n] in
/-- Step one initial vector of de Rham coefficients in one coordinate
direction, matching flat sections (including 0). -/
public lemma coordinate_solution [DecidableEq ι] {z} (hz : z ∈ c.s) (i : ι) (v : n → ℂ) :
    ∃ g, g (z i) = v ∧
      HasDerivAt g (- (((m i).map (c.pt z)).mulVec v)) (z i) ∧
      ∀ᶠ w in 𝓝 (z i), ∃ hw, ∀ b,
        ConnectionEquation c e b ⟨z,hz⟩ v → ConnectionEquation c e b ⟨update z i w,hw⟩ (g w) := by
  let p (u) := (c.pt (update z i u)).toRingHom
  have hol (r u) (hu : update z i u ∈ c.s) : AnalyticAt ℂ (fun w => p w r) u :=
    (c.hol r _ hu).comp (OAI.Analysis.analyticAt_update ..)
  obtain ⟨ρ, hρ, sub, solve⟩ := OAI.Analysis.ODE.Linear.matrix
    (fun k l w => p w (m i k l)) (fun _ _ => hol _ _ (by simpa)) _ (c.freeze ax hz i)
  obtain ⟨g, init, dg⟩ := solve v

  -- Lift the horizontal solution to Betti.
  let U : Opens ℂ := ⟨ball (z i) ρ, isOpen_ball⟩
  have mem : z i ∈ U := mem_ball_self hρ
  have : ContractibleSpace U := (convex_ball _ ρ).contractibleSpace ⟨_, mem⟩
  let b : EtaleCoordinateDisk (a i) U :=
    { eval := fun u => p u
      κ := _
      base := fun u => (sub u.property).2.2
      coord := fun u => (sub u.property).2.1
      hol :=
        { toFun := fun r => HolFunc.mk _ (fun _ hu => hol r _ (sub hu).1)
          map_zero' := HolFunc.ext fun u => map_zero (p u)
          map_one' := HolFunc.ext fun u => map_one (p u)
          map_add' := fun _ _ => HolFunc.ext fun u => map_add (p u) _ _
          map_mul' := fun _ _ => HolFunc.ext fun u => map_mul (p u) _ _ }
      eval_hol := fun _ => RingHom.ext fun _ => rfl }
  obtain ⟨x, hx⟩ := b.exists_flatSection F smooth W d e (m i) (coeff i) g (fun l u => dg l u u.property)
  let f : C(U, c.s) :=
    ⟨fun u => ⟨_, (sub u.property).1⟩,
      by
        have uc : Continuous (fun u : U => update z i u.val) :=
          continuous_const.update i continuous_subtype_val
        exact uc.subtype_mk _⟩
  refine ⟨flip g, funext init, hasFDerivAtFilter_pi'.mpr fun k => ?_, ?_⟩
  · have deriv := dg k (z i) mem
    simp only [init, p, update_eq_self] at deriv
    exact deriv
  filter_upwards [U.isOpen.eventually_mem mem] with w hw
  refine ⟨(sub hw).1, fun b h => ConnectionEquation.move b stability f _ x hx ⟨_, mem⟩ ⟨w, hw⟩ ?_⟩
  rwa [show f ⟨_,mem⟩ = ⟨z,hz⟩ from Subtype.ext (update_eq_self i z), funext init]

omit [DecidableEq n] in
lemma direction [DecidableEq ι] (h : Reads c e v)
    {z} (hz : z ∈ c.s) (i : ι) :
    HasDerivAt (fun u => v (update z i u)) (- (((m i).map (c.pt z)).mulVec (v z))) (z i) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨g, -, dg, hg⟩ := coordinate_solution ax smooth stability coeff hz i (v z)
  apply dg.congr_of_eventuallyEq
  filter_upwards [hg] with w hw
  obtain ⟨_, h⟩ := hw
  exact ((hb ..).mp (h b ((hb ..).mpr rfl))).symm

-- Apply the coordinate equations column by column.
lemma horizontal_of_framed {f : W.map F ⟶ Z} {b : n → Z.probeB c.probe ℚ d} {X : c.s → HodgeSystem n}
    (h : ∀ z, Framed f e (c.p z).toRingHom
      (fun j => Z.evB ℚ d c.probe z rfl (b j)) (X z)) :
    HorizontalFamily c.p X (form K t m) := by
  refine ⟨?_, fun σ z w eq => Framed.conjugate σ eq (h z) (h w)⟩
  intro γ g _ hg k j
  classical
  let v z := if hz : z ∈ c.s then (X ⟨z, hz⟩).P.val.col j else 0
  have vz (z : c.s) : v z = (X z).P.val.col j := dite_eq_left z.property
  let M z i := (m i).map (c.pt z)
  have dir z hz := direction ax smooth stability coeff (reads h j v vz) (z := z) hz
  have hol : AnalyticAt ℂ v (g 0) :=
    OAI.Analysis.analyticAt_of_matrix_partialDerivatives (flip M) v ((c.isOpen.eventually_mem (g 0).property).mono fun z hz i =>
      ⟨fun _ _ => (c.hol _ _ hz).continuousAt, dir z hz i⟩)
  let p := fun i => γ.velocity (t i)
  have dg : HasDerivAt (fun u => (g u).val) p 0 := by
    have dr : HasDerivAt (fun u => γ.point u ∘ t) p 0 :=
      hasFDerivAtFilter_pi'.mpr fun i => γ.hasDerivAt_velocity (t i)
    apply dr.congr_of_eventuallyEq
    filter_upwards [hg] with u hu
    rw [← hu]
    exact (c.coord (g u).property).symm
  have vv := hol.differentiableAt.hasFDerivAt.comp_hasDerivAt _ dg
  have matrix : (form K t m).map γ.contractDifferential = ∑ i, p i • M (g 0) i := by
    ext k l
    simp only [form, M, Matrix.map_apply, Matrix.of_apply, map_sum, Matrix.sum_apply,
      Matrix.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, γ.contractDifferential_D, show c.pt (g 0) = _ from hg.self_of_nhds]
    exact mul_comm _ _
  rw [OAI.Analysis.fderiv_mulVec_of_partialDerivatives (M (g 0)) v hol (dir _ (g 0).property) p, ← matrix] at vv
  simp only [Function.comp_def, vz] at vv
  exact hasFDerivAtFilter_pi'.mp vv k

end Derivatives

public lemma stable_of_stiff {T : Type} [TopologicalSpace T] {p : C(T, (Sp A).pt ℂ)}
    (h : Y.Stiff (SFT.anOver _) p) (d : ℤ) :
    Stable Y d p := by
  intro D _ _ g u v a b eq
  let q : Path.Homotopic.Quotient u v := .mk (PathConnectedSpace.somePath _ _)
  exact (h.tr_map_ev ℂ d g q a).symm.trans
    ((congrArg _ eq).trans (h.tr_map_ev ℂ d g q b))

public theorem LocalComparison.of_prerequisites [Geo.Comparison] [Betti.AnRegular] [Betti.StiffGeometry] :
    LocalComparison where
  stable p V d := by
    refine stable_of_stiff (stiff_of_rigid fun j => ?_) _
    change ((SFT.anOver _).obj (V.X j).U).Rigid _
    exact SFT.rigid_of_sncAt _ (V.X j).j
      (fun _ _ => (V.X j).snc.sncAt _) (fun x => ∀ i, ¬ x i) (V.X j).range
  horizontal ax _ _ _ _ _ _ _ smooth stability _ _ _ _ _ _ coeff _ _ framed :=
    horizontal_of_framed ax smooth stability coeff framed

end OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin
