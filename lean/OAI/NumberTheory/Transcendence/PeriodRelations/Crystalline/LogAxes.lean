module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogSite
public import OAI.NumberTheory.Transcendence.Geo.Log.SNCBundle
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Log-polynomial axes

Uniform étale coordinates for the two cases of `Clear`, and stability under BC.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry Filter Topology

set_option maxHeartbeats 12000

variable {R S ι κ : Type} [CommRing R] [CommRing S]
  {X : Fam R} {Y : Fam S}

/-- Log coordinates inducing an étale chart, at a point. -/
structure AxesAt (X : Fam R) (z : ι → X.log.Raw) (x : X.X) : Prop where
  reg (i : ι) : X.log.RegAt x (z i)
  free : (X.log.stalk x).IsFreeChart (fun i => z i x)
  et : X.π.hom.Chart x (fun i => X.total.α x (z i x))

def Axes (X : Fam R) (z : ι → X.log.Raw) : Prop := ∀ x, AxesAt X z x

/-- Locally has axes. -/
def Vivid (X : Fam R) : Prop :=
  ∀ x : X.X, ∃ (ι : Type) (_ : Finite ι) (z : ι → X.log.Raw), ∀ᶠ y in 𝓝 x, AxesAt X z y

variable {x : X.X} {z : ι → X.log.Raw}

namespace AxesAt

lemma isCoord [Finite ι] (h : AxesAt X z x) :
    PLRing.Hom.IsCoord.{0} (X.π.stalkMap x) (fun i => .inr (z i x)) := by
  have c := h.et.reindex (Equiv.sumEmpty ι Empty)
  have c' : X.π.hom.Chart x (Sum.elim (fun i => X.total.α x (z i x)) Empty.elim) := by
    refine Eq.mp (congrArg _ ?_) c
    funext i; cases i with
    | inl => rfl
    | inr i => cases i
  exact (X.π.isCoord_free (LogSch.trivialAt_units _ _) h.free c').reindex
    (Equiv.sumEmpty ι Empty).symm

lemma base [Finite ι] (h : AxesAt X z x) :
    PLRing.Hom.IsCoord.{0} ((baseChart X).stalk x) (fun i => .inr (z i x)) :=
  h.isCoord.precomp ((LogSch.unitsChart_isAffine R).isEt _)

private lemma pull {f : Y.total ⟶ X.total} {y : Y.X}
    (h : AxesAt X z (f.hom y)) (s : f.IsStrict)
    (et : Y.π.hom.Chart y (fun i => f.hom.mapOs y (X.total.α (f.hom y) (z i _)))) :
    AxesAt Y (f.rawMap ∘ z) y where
  reg i := f.log.regAt (h.reg i)
  free := h.free.map (s y)
  et := by
    refine Eq.mp (congrArg _ ?_) et
    funext i
    exact (f.log.stalk y).comm _ |>.symm

lemma bc {σ : R →+* S} {f : Across σ Y X} {y : Y.X}
    (h : AxesAt X z (f.hom.hom y)) (bc : f.IsBC) : AxesAt Y (f.hom.rawMap ∘ z) y :=
  h.pull bc.strict (h.et.baseChange bc.sq)

lemma etale {U : Fam R} (f : U ⟶ X) [Etale f.hom.hom] {y : U.X}
    (h : AxesAt X z (f.hom.hom y)) (s : f.hom.IsStrict) :
    AxesAt U (f.hom.rawMap ∘ z) y := by
  apply h.pull s
  rw [← f.over]
  exact h.et.precomp (f.hom.hom.etaleAt y)

end AxesAt

namespace Vivid

lemma coord (hx : Vivid X) : X.π.HasCoord := by
  apply LogSch.Hom.HasCoord.of_free (fun _ => LogSch.trivialAt_units _ _)
  intro x
  obtain ⟨_, _, z, h⟩ := hx x
  have g := h.self_of_nhds
  exact ⟨_, inferInstance, fun i => z i x, g.free, g.et.coord⟩

lemma charted (hx : Vivid X) : LogSite.Charted X where
  hc := hx.coord
  coord x := by
    obtain ⟨_, _, z, h⟩ := hx x
    exact ⟨_, inferInstance, z, h.self_of_nhds.reg, h.mono (fun _ a => a.base)⟩

lemma smooth (hx : Vivid X) : Smooth X.π.hom := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨_, _, _, h⟩ := hx x
  exact h.self_of_nhds.et.smoothAt

lemma vb (hx : Vivid X) : X.diff.omega.VB := by
  intro x
  obtain ⟨_, _, z, h⟩ := hx x
  exact ⟨_, inferInstance, X.freeAt_of_free (.of_forall fun _ => LogSch.trivialAt_units _ _)
    z h.self_of_nhds.reg (h.mono fun _ a => a.free) h.self_of_nhds.et.coord⟩

lemma bc (hx : Vivid X) {σ : R →+* S} {f : Across σ Y X} (bc : f.IsBC) :
    Vivid Y := by
  intro y
  obtain ⟨_, _, z, h⟩ := hx (f.hom.hom y)
  exact ⟨_, inferInstance, _, ((f.hom.hom.continuous.tendsto y).eventually h).mono
    (fun _ a => a.bc bc)⟩

lemma etale {U : Fam R} (hx : Vivid X) (f : U ⟶ X) [Etale f.hom.hom]
    (s : f.hom.IsStrict) : Vivid U := by
  intro y
  obtain ⟨_, _, z, h⟩ := hx (f.hom.hom y)
  exact ⟨_, inferInstance, _, ((f.hom.hom.continuous.tendsto y).eventually h).mono
    (fun _ a => a.etale f s)⟩

end Vivid

section extend

private lemma translate (f : R →+* S) (u v : ι → S)
    (h : f.FormalChart u) (e : ∀ i, v i = u i ∨ v i = u i - 1) :
    f.FormalChart v := by
  let _ := f.toAlgebra
  have h' : (algebraMap R S).FormalChart u := h
  refine RingHom.FormalChart.of_basis h.formallySmooth h'.basis fun i => ?_
  rw [h'.basis_apply]
  rcases e i with eq|eq
  · rw [eq]
  · rw [eq, map_sub]; simp

private lemma lift_unit (a : X.X.Os x) :
    ∃ t : X.log.Raw, X.log.RegAt x t ∧ IsUnit (X.log.raw t x) ∧
    (X.log.raw t x = a ∨ X.log.raw t x = a - (1 : X.X.Os x)) := by
  have : ∃ b : X.X.Os x, IsUnit b ∧ (b = a ∨ b = a - 1) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with ha|ha
    · exact ⟨_, ha, .inl rfl⟩
    · exact ⟨_, ha.neg, .inr (neg_sub _ _)⟩
  obtain ⟨_, ⟨u, rfl⟩, e⟩ := this
  obtain ⟨t, hr, eq⟩ := X.log.exists_regAt ((X.total.isLog x).unit u)
  have ht : X.log.raw t x = u.val :=
    (congrArg (X.total.α x) eq).trans ((X.total.isLog x).α_unit u)
  exact ⟨t, hr, by rw [ht]; exact u.isUnit, by rwa [ht]⟩

lemma extend_axes [Finite ι]
    (r : ∀ i, X.log.RegAt x (z i))
    (f : ∀ᶠ y in 𝓝 x, (X.log.stalk y).IsFreeChart (fun i => z i y))
    (c : X.π.hom.Coord x (fun i => X.total.α x (z i x))) :
    ∃ (κ : Type) (_ : Finite κ) (w : κ → X.log.Raw), ∀ᶠ y in 𝓝 x, AxesAt X w y := by
  obtain ⟨u, h⟩ := c.exists_chart
  choose t rt hut et using fun j => lift_unit (X := X) (u j)
  let w := Sum.elim z t
  have rw' : ∀ i, X.log.RegAt x (w i) := Sum.rec r rt
  let a := X.log.raw ∘ w
  have ra : ∀ i, X.X.RegAt x (a i) := fun i =>
    X.X.regAt_𝒪.mp (PrelogSh.raw_regAt (rw' i))
  have c' : X.π.hom.Chart x (fun i => a i x) :=
    ⟨h.fpAt, translate _ _ _ h.formal (Sum.rec (fun _ => .inl rfl) et)⟩
  have un : ∀ᶠ y in 𝓝 x, ∀ j, IsUnit (a (.inr j) y) :=
    eventually_all.mpr fun j => (ra _).eventually_isUnit (hut j)
  refine ⟨_, inferInstance, w, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (rw' i).eventually), f, c'.eventually a ra, un]
    with y ry fy cy uy
  refine ⟨ry, (Prelog.IsFreeChart.restrict Sum.inl (Sum.inl_injective) ?_).mp fy, cy⟩
  rintro (i | j) hi
  · exact (hi ⟨_, rfl⟩).elim
  · exact uy j

lemma Vivid.strict (hs : X.π.IsStrict) (hx : Smooth X.π.hom) : Vivid X := by
  intro x
  refine extend_axes (z := Empty.elim) (fun i => i.elim) ?_
    (Scheme.Hom.coord_empty.mpr (X.π.hom.smoothAt x))
  refine .of_forall fun y => ?_
  have h := (Prelog.IsFreeChart.trivial (x := Empty.elim)
    (LogSch.trivialAt_units (Sp R) (X.π.hom y))).map (hs y)
  exact Eq.mp (congrArg _ (funext (fun i => i.elim))) h

lemma Vivid.boundary {D : ι → X.X.IdealSheafData} (h : X.Boundary D) : Vivid X := by
  induction h using LogFam.Boundary.inductionOn with
  | case D f s =>
    intro x
    have := s.finite
    obtain ⟨z, hz⟩ := LogSch.exists_raw_active_chart (s.sncAt x)
    have hx := hz.self_of_nhds
    exact extend_axes (z := z) (fun i => (hx.2.2.1 i).1) (hz.mono fun _ a => a.1) hx.2.1

lemma Clear.vivid (h : Clear X) : Vivid X := by
  induction h with
  | strict hs hx => exact .strict hs hx
  | boundary hx => exact .boundary hx
  | bc _ hf ih => exact ih.bc hf

end extend

namespace Axes

lemma vivid [Finite ι] (h : Axes X z) : Vivid X :=
  fun _ => ⟨_, inferInstance, z, .of_forall h⟩

lemma bc (h : Axes X z) {σ : R →+* S} {f : Across σ Y X} (bc : f.IsBC) :
    Axes Y (f.hom.rawMap ∘ z) := fun _ => (h _).bc bc

lemma etale (h : Axes X z) {U : Fam R} (f : U ⟶ X) [Etale f.hom.hom] (s : f.hom.IsStrict) :
    Axes U (f.hom.rawMap ∘ z) := fun _ => (h _).etale f s

end Axes

lemma strict_open (X : Fam R) (V : X.X.Opens) :
    ∃ (U : Fam R) (j : U ⟶ X), j.hom.IsStrict ∧ IsOpenImmersion j.hom.hom ∧
      Set.range j.hom.hom = V ∧ (IsAffineOpen V → IsAffine U.X) := by
  let f := X.total.pullMap V.ι
  exact ⟨⟨_, f ≫ X.π⟩, LogFam.homMk f rfl, LogSch.pullMap_strict _ _,
    inferInstanceAs (IsOpenImmersion V.ι), V.range_ι, fun h => h⟩

lemma Vivid.affine (hx : Vivid X) (N : Set X.X) (n : N ∈ 𝓝 x) :
    ∃ (U : Fam R) (j : U ⟶ X), j.hom.IsStrict ∧ IsOpenImmersion j.hom.hom ∧
      Set.range j.hom.hom ⊆ N ∧ x ∈ Set.range j.hom.hom ∧ IsAffine U.X ∧
      ∃ (ι : Type) (_ : Finite ι) (z : ι → U.log.Raw), Axes U z := by
  obtain ⟨_, _, z, h⟩ := hx x
  obtain ⟨D, sub, d, m⟩ := mem_nhds_iff.mp (inter_mem n h)
  obtain ⟨V, a, v, le⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨D,d⟩) m
  obtain ⟨U, j, s, o, r, u⟩ := strict_open X V
  have b : Set.range j.hom.hom ⊆ D := r.symm ▸ le
  exact ⟨U, j, s, o, fun _ p => (sub (b p)).1, r.symm ▸ v, u a,
    _, inferInstance, j.hom.rawMap ∘ z, fun y => (sub (b ⟨y, rfl⟩)).2.etale j s⟩

namespace Axes

variable (h : Axes X z)

lemma reg (h : Axes X z) (i : ι) : X.log.RegOn Set.univ (z i) :=
  fun x _ => (h x).reg i

def projection (h : Axes X z) : X.X ⟶ Sp (MvPolynomial ι R) :=
  Scheme.Hom.ofSpCoord (MvPolynomial.eval₂Hom X.π.hom.spCoord (X.log.raw ∘ z)) (by
    intro a x _
    induction a using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]; exact X.π.hom.regAt_spCoord a x
    | add _ _ p q => rw [map_add]; exact p.add q
    | mul_X _ i p =>
      rw [map_mul, MvPolynomial.eval₂Hom_X']
      exact p.mul (X.X.regAt_𝒪.mp (PrelogSh.raw_regAt ((h x).reg i))))

lemma proj_over : h.projection ≫ Sp.map MvPolynomial.C = X.π.hom :=
  Scheme.Hom.ext_spCoord _ _ fun a => by
    rw [Scheme.Hom.spCoord_comp_map, projection, Scheme.Hom.spCoord_ofSpCoord,
      MvPolynomial.eval₂Hom_C]

lemma proj_X (i : ι) : h.projection.spCoord (MvPolynomial.X i) = X.log.raw (z i) := by
  rw [projection, Scheme.Hom.spCoord_ofSpCoord, MvPolynomial.eval₂Hom_X']
  rfl

lemma proj_etale [Finite ι] : Etale h.projection := by
  rw [Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  refine Scheme.Hom.Chart.etaleAt_of_comp ?_ (Sp.chart_mvPolynomial _)
  rw [proj_over]
  refine Eq.mp (congrArg _ (funext fun i => ?_)) (h x).et
  exact congrFun (h.proj_X i).symm x

lemma poly_ext {W : Scheme.{0}} {f g : W ⟶ Sp (MvPolynomial ι R)}
    (e : f ≫ Sp.map MvPolynomial.C = g ≫ Sp.map MvPolynomial.C)
    (eq : ∀ i, f.spCoord (MvPolynomial.X i) = g.spCoord (MvPolynomial.X i)) : f = g :=
  Scheme.Hom.ext_spCoord _ _ <| DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (fun a => by rw [← Scheme.Hom.spCoord_comp_map, ← Scheme.Hom.spCoord_comp_map, e]) eq)

lemma proj_eq {g : X.X ⟶ Sp (MvPolynomial ι R)}
    (e : g ≫ Sp.map MvPolynomial.C = X.π.hom)
    (eq : ∀ i, g.spCoord (MvPolynomial.X i) = X.log.raw (z i)) :
    h.projection = g :=
  poly_ext (h.proj_over.trans e.symm) (fun i => (h.proj_X i).trans (eq i).symm)

private lemma chart {U : LogSch} (f : U.X ⟶ Sp R) (t : ι → R) (w : ι → U.log.Raw)
    (r : ∀ i, U.log.RegOn Set.univ (w i))
    (e : ∀ i, f.spCoord (t i) = U.log.raw (w i)) :
    ∃ c : U.Chart (Prelog.free t).bundle, c.geom = f ∧
      ∀ i, c.map (Prelog.FreeM.gen i) = w i := by
  let d := PLRingSh.Chart.sectionsChart U.PL
  let v (i) : U.PL.sections.log.M := Sheets.mkGlobal _ (w i)
    (fun _ => Sheets.RegOn.good (fun x _ => r i (Set.mem_univ x)))
  let ϕ : (Prelog.free t).Hom U.PL.sections.log (U.fromSp f).sections.ring :=
    Prelog.freeHom v (fun i => Sheets.Hom.ext (funext fun x => funext fun _ =>
      congrFun (e i).symm x))
  refine ⟨d.pre ϕ.bundle, Scheme.Hom.ext_spCoord _ _ (fun a => ?_), fun i => ?_⟩
  · rw [PLRingSh.Chart.spCoord_geom]
    rfl
  · exact congrArg d.map (Prelog.FreeM.lift_gen v i)

lemma lift (h : Axes X z) {U : LogSch} (f : U.X ⟶ X.X) (w : ι → U.log.Raw)
    (r : ∀ i, U.log.RegOn Set.univ (w i))
    (e : ∀ i, f.rawMap (X.log.raw (z i)) = U.log.raw (w i)) :
    ∃ g : U ⟶ X.total, g.hom = f ∧ ∀ i, g.rawMap (z i) = w i := by
  obtain ⟨c, ec, hc⟩ := chart h.projection MvPolynomial.X z h.reg h.proj_X
  have s : c.IsStrict := fun x =>
    (Prelog.IsFreeChart.iff_strict _ (fun i => z i x) (fun i => congrFun (hc i) x)).mp
      (h x).free
  obtain ⟨d, ed, hd⟩ := chart (f ≫ h.projection) MvPolynomial.X w r (fun i => by
    rw [Scheme.Hom.comp_spCoord, h.proj_X, e])
  refine ⟨s.liftLog d f (by rw [ec, ed]), rfl, fun i => ?_⟩
  rw [← hc, ← PLRingSh.Chart.pull_map, s.pull_liftLog, hd]

lemma strict (h : Axes X z) {f : Y.total ⟶ X.total} {w : ι → Y.log.Raw} (k : Axes Y w)
    (e : ∀ i, f.rawMap (z i) = w i) : f.IsStrict := by
  intro y
  apply (h _).free.strict_of_map
  exact Eq.mp (congrArg _ (funext (fun i => congrFun (e i).symm y))) (k y).free

lemma hom_ext (h : Axes X z) {U : LogSch} {f g : U ⟶ X.total} (e : f.hom = g.hom)
    (eq : ∀ i, f.rawMap (z i) = g.rawMap (z i)) : f = g := by
  obtain ⟨f, F⟩ := f
  obtain ⟨g, G⟩ := g
  change f = g at e
  subst g
  exact congrArg _ (PrelogSh.Map.ext (funext fun x =>
    (h _).free.ext (U.isLog x) (fun i => congrFun (eq i) x)))

/-- An étale scheme over the polynomial ring can always be viewed
as a family with axes. Continuation style permits retaining
arbitrary data on the original scheme. -/
@[elab_as_elim]
lemma induction [Finite ι] {motive : (U : Scheme) → (U ⟶ Sp (MvPolynomial ι R)) → Prop}
    (U : Scheme) (f : U ⟶ Sp (MvPolynomial ι R)) (et : Etale f)
    (mk : ∀ (X : Fam R) (z : ι → X.log.Raw) (h : Axes X z), motive X.X h.projection) :
    motive U f := by
  let B := (Prelog.free (MvPolynomial.X : ι → MvPolynomial ι R)).bundle
  let L := LogSch.affine B
  let X : Fam R := ⟨L.pull f, LogSch.toUnits _ (f ≫ Sp.map MvPolynomial.C)⟩
  let c : X.total.Chart B := (LogSch.affineChart B).pull (L.pullMap f)
  have s : c.IsStrict := (LogSch.affineChart_isAffine B).strict.pull (L.pullMap_strict f)
  let z : ι → X.log.Raw := c.map ∘ Prelog.FreeM.gen
  have e (i) : f.spCoord (MvPolynomial.X i) = X.log.raw (z i) :=
    ((c.comm (Prelog.FreeM.gen i)).trans
      (congrArg c.ring (Prelog.free_α_gen _ i))).symm
  have h : Axes X z := by
    intro x
    refine ⟨fun i => (c.global_map (Prelog.FreeM.gen i)).regOn Set.univ (Set.mem_univ x),
      .of_strict (s x) _ (fun _ => rfl), ?_⟩
    exact Eq.mp (congrArg _ (funext fun i => congrFun (e i) x))
      ((Sp.chart_mvPolynomial _).precomp (f.etaleAt x))
  exact (h.proj_eq rfl e) ▸ mk X z h

end Axes
end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline


set_option maxHeartbeats 15000

variable {R S ι : Type} [CommRing R] [CommRing S]

section
open Algebra MvPolynomial Function
variable [Algebra R S]

private lemma kernel_jac [DecidableEq ι] [Algebra.FormallyUnramified R S]
    (p : Generators R S ι) (i : ι) :
    ∃ a : MvPolynomial ι R, aeval p.val a = 0 ∧
      ∀ j, aeval p.val (pderiv j a) = if j = i then 1 else 0 := by
  obtain ⟨x, hx⟩ := (Extension.exact_cotangentComplex_toKaehler
    (P := p.toExtension) (p.cotangentSpaceBasis i)).mp (Subsingleton.elim ..)
  obtain ⟨b, rfl⟩ := Extension.Cotangent.mk_surjective x
  rw [Extension.cotangentComplex_mk] at hx
  refine ⟨b.val, (p.algebraMap_apply _).symm.trans b.prop, fun j => ?_⟩
  refine (one_mul _).symm.trans ((p.cotangentSpaceBasis_repr_tmul 1 b.val j).symm.trans ?_)
  refine (congrArg (fun x => p.cotangentSpaceBasis.repr x j) hx).trans ?_
  simp [Finsupp.single_apply, eq_comm]

private lemma jacobian_one [Fintype ι] [DecidableEq ι]
    (p : Generators R S ι) (a : ι → MvPolynomial ι R)
    (ha : Ideal.span (Set.range a) ≤ RingHom.ker (aeval p.val))
    (hj : ∀ i j, aeval p.val (pderiv j (a i)) = if j = i then 1 else 0) :
    Ideal.Quotient.liftₐ (Ideal.span (Set.range a)) (aeval p.val) (fun _ h => ha h)
      (PreSubmersivePresentation.naive (v := a) id injective_id).jacobian = 1 := by
  let P := PreSubmersivePresentation.naive (v := a) id injective_id
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  change aeval p.val P.jacobiMatrix.det = 1
  rw [AlgHom.map_det]
  refine (congrArg Matrix.det ?_).trans Matrix.det_one
  ext i j
  rw [Matrix.one_apply]
  exact (congrArg (aeval p.val) (PreSubmersivePresentation.jacobiMatrix_naive
    (v := a) _ _ _ _ i j)).trans (hj j i)

private lemma envelope_aux [Finite ι]
    {A : Type} [CommRing A] [Algebra R A] (P : PreSubmersivePresentation R A ι ι)
    (f : A →ₐ[R] S) (sur : Surjective f) (u : IsUnit (f P.jacobian)) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (g : T →ₐ[R] S),
      Etale R T ∧ Surjective g := by
  let T := Localization.Away P.jacobian
  refine ⟨T, _, _, IsLocalization.Away.liftAlgHom _ u, ?_, fun s => ?_⟩
  · let L := SubmersivePresentation.localizationAway T P.jacobian
    let E : SubmersivePresentation R T _ _ := {
      toPreSubmersivePresentation := L.toPreSubmersivePresentation.comp P
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit _).mul L.jacobian_isUnit }
    have := E.isStandardSmoothOfRelativeDimension (n := 0) (by simp [Presentation.dimension])
    infer_instance
  · obtain ⟨a, rfl⟩ := sur s
    refine ⟨algebraMap A T a, ?_⟩
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl

/-- Global affine étale envelope with a closed immersion. -/
lemma envelope [Algebra.FormallyUnramified R S] (ft : Algebra.FiniteType R S) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (g : T →ₐ[R] S),
      Etale R T ∧ Surjective g := by
  obtain ⟨n, ⟨p⟩⟩ := Algebra.FiniteType.iff_exists_generators.mp ft
  choose a ha hj using kernel_jac p
  let I := Ideal.span (Set.range a)
  have h : I ≤ RingHom.ker (aeval p.val) := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  refine envelope_aux (.naive (v := a) id injective_id)
    (Ideal.Quotient.liftₐ I (aeval p.val) (fun _ hx => h hx)) (fun s => ?_)
    ((jacobian_one p a h hj).symm ▸ isUnit_one)
  obtain ⟨x, rfl⟩ := p.aeval_val_surjective s
  exact ⟨Ideal.Quotient.mk I x, rfl⟩

end
open CategoryTheory AlgebraicGeometry

private lemma geom_envelope {X : Scheme} [IsAffine X] (f : X ⟶ Sp R)
    [LocallyOfFiniteType f] [FormallyUnramified f] :
    ∃ (Y : Scheme) (g : Y ⟶ Sp R) (j : X ⟶ Y), IsAffine Y ∧ Etale g ∧
      IsClosedImmersion j ∧ j ≫ g = f := by
  obtain ⟨a, e⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  let _ := a.hom.toAlgebra
  have ft := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := a)).mp
    (by rw [e]; infer_instance)
  have : Algebra.FormallyUnramified R Γ(X, ⊤) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified) (φ := a)).mp
      (by
        rw [e]
        exact MorphismProperty.comp_mem (@FormallyUnramified) _ _ inferInstance inferInstance)
  obtain ⟨T, _, _, g, et, sur⟩ := envelope (R := R) (S := Γ(X, ⊤)) ft
  let b := CommRingCat.ofHom (algebraMap R T)
  let j := CommRingCat.ofHom g.toRingHom
  have := IsClosedImmersion.spec_of_surjective j sur
  refine ⟨_, Spec.map b, X.isoSpec.hom ≫ Spec.map j, inferInstance,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_, inferInstance, ?_⟩
  · exact RingHom.etale_algebraMap.mpr et
  have eq : b ≫ j = a := by ext x; exact g.commutes x
  rw [Category.assoc, ← Spec.map_comp, eq, e, X.isoSpec.hom_inv_id_assoc]

private lemma clopen_basic (X : Scheme.{0}) {V : Set X} (h : IsClopen V) :
    ∃ s : Γ(X, ⊤), (X.basicOpen s : Set X) = V := by
  classical
  let t : X.Raw := fun x => if x ∈ V then 1 else 0
  have r : X.RegOn (⊤ : X.Opens) t := by
    intro x _
    by_cases v : x ∈ V
    · apply (X.regAt_one x).congr
      filter_upwards [h.isOpen.mem_nhds v] with y hy using (ite_eq_left hy).symm
    · apply (X.regAt_zero x).congr
      filter_upwards [h.compl.isOpen.mem_nhds v] with y hy using (ite_eq_right hy).symm
  refine ⟨r.sectionOf, Set.ext fun x => ?_⟩
  have m : x ∈ (⊤ : X.Opens) := trivial
  rw [SetLike.mem_coe, X.mem_basicOpen _ _ m]
  change IsUnit (X.germOs _ x m _) ↔ _
  rw [r.germOs_sectionOf]
  by_cases v : x ∈ V <;> simp [t, v]

private lemma cut {X P Y : Scheme.{0}} [IsAffine Y] (j : X ⟶ P) (q : P ⟶ Y)
    [IsClosedImmersion j] [IsOpenImmersion j] [IsClosedImmersion q] :
    ∃ (U : Y.Opens) (d : X ⟶ U), IsAffineOpen U ∧ IsPullback d j U.ι q := by
  obtain ⟨s, e⟩ := clopen_basic P (V := Set.range j)
    ⟨j.isClosedEmbedding.isClosed_range, j.isOpenEmbedding.isOpen_range⟩
  obtain ⟨t, ht⟩ := q.app_surjective ⊤ (isAffineOpen_top _) s
  let U := Y.basicOpen t
  have eq : q ⁻¹' Set.range U.ι = Set.range j := by
    rw [U.range_ι]
    change (q ⁻¹ᵁ Y.basicOpen t : Set P) = _
    rwa [q.preimage_basicOpen, ht]
  have h : Set.range (j ≫ q) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    exact (eq.ge ⟨x, rfl⟩)
  have w := IsOpenImmersion.lift_fac _ _ h
  refine ⟨U, _, (isAffineOpen_top _).basicOpen _, .mk' w (fun _ _ _ _ => (cancel_mono j).mp)
    (fun _ a b e => ?_)⟩
  have g : Set.range b ⊆ Set.range j := by
    rw [← eq]
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, congr($(e) x)⟩
  refine ⟨_, ?_, IsOpenImmersion.lift_fac _ _ g⟩
  rw [← cancel_mono U.ι, Category.assoc, w, e, ← Category.assoc,
    IsOpenImmersion.lift_fac]

open Limits

/-- Lifting an affine étale scheme over a quotient ring. -/
lemma etale_affine_lift {X : Scheme} [IsAffine X] (f : X ⟶ Sp S) [Etale f]
    (q : Sp S ⟶ Sp R) [IsClosedImmersion q] :
    ∃ (Y : Scheme) (g : Y ⟶ Sp R) (j : X ⟶ Y), IsAffine Y ∧ Etale g ∧
      IsPullback j f g q := by
  have : FormallyUnramified (f ≫ q) :=
    MorphismProperty.comp_mem (@FormallyUnramified) f q inferInstance inferInstance
  obtain ⟨Y, g, j, _, _, _, e⟩ := geom_envelope (f ≫ q)
  let a := pullback.fst g q
  let b := pullback.snd g q
  let d := pullback.lift j f e
  have : IsClosedImmersion (d ≫ a) := by unfold d a; rw [pullback.lift_fst]; infer_instance
  have := IsClosedImmersion.of_comp d a
  have ed : d ≫ b = f := pullback.lift_snd ..
  have : Etale (d ≫ b) := by rw [ed]; infer_instance
  have := Etale.of_comp d b
  have := IsOpenImmersion.of_flat_of_mono d
  obtain ⟨U, i, u, sq⟩ := cut d a
  refine ⟨U, U.ι ≫ g, i, u, inferInstance, ?_⟩
  rw [← ed]
  exact sq.paste_vert (.of_hasPullback g q)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma polynomial_square (q : R →+* S) :
    IsPullback (Sp.map (MvPolynomial.map q (σ := ι))) (Sp.map MvPolynomial.C)
      (Sp.map MvPolynomial.C) (Sp.map q) := by
  let _ := q.toAlgebra
  exact ((CommRingCat.isPushout_iff_isPushout.mpr
    (inferInstance : Algebra.IsPushout R (MvPolynomial ι R) S
      (MvPolynomial ι S))).op.map Scheme.Spec).flip

namespace Axes

variable {X : Fam R} {Y : Fam S}
    {z : ι → X.log.Raw} {w : ι → Y.log.Raw} (h : Axes X z) (k : Axes Y w)

lemma bc_lift {q : R →+* S} {j : Y.X ⟶ X.X}
    (sq : IsPullback j k.projection h.projection (Sp.map (MvPolynomial.map q))) :
    ∃ d : Across q Y X, d.IsBC ∧ d.hom.hom = j ∧ ∀ i, d.hom.rawMap (z i) = w i := by
  have e (i) : j.rawMap (X.log.raw (z i)) = Y.log.raw (w i) := by
    rw [← h.proj_X, ← Scheme.Hom.comp_spCoord, sq.w, Scheme.Hom.spCoord_comp_map,
      MvPolynomial.map_X, k.proj_X]
  obtain ⟨d, rfl, ed⟩ := h.lift j w k.reg e
  have b := sq.paste_vert (polynomial_square q)
  rw [proj_over, proj_over] at b
  exact ⟨⟨d, LogSch.toUnits_ext b.w⟩,
    ⟨h.strict k ed, LogSch.unitsMap_strict _, b⟩, rfl, ed⟩

/-- Lifting axes along any coefficient surjection. -/
lemma raise [Finite ι] (k : Axes Y w) [IsAffine Y.X] {q : R →+* S}
    (s : Function.Surjective q) :
    ∃ (X : Fam R) (z : ι → X.log.Raw) (d : Across q Y X),
      IsAffine X.X ∧ Axes X z ∧ d.IsBC ∧ ∀ i, d.hom.rawMap (z i) = w i := by
  have : IsClosedImmersion (Sp.map (MvPolynomial.map q (σ := ι))) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (polynomial_square q).flip
      (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom q) s)
  have := k.proj_etale
  obtain ⟨U, g, j, u, et, sq⟩ :=
    etale_affine_lift k.projection (Sp.map (MvPolynomial.map q))
  revert u j
  refine Axes.induction U g et ?_
  intro X z h j u sq
  obtain ⟨d, b, -, e⟩ := h.bc_lift k sq
  exact ⟨X, z, d, u, h, b, e⟩

end Axes

theorem LogSite.Charts.assemblyStep : LogSite.Charts where
  charted _ h := h.vivid.charted
  lifts _ a ha X h x U hx := by
    obtain ⟨X', i, s, o, b, m, _, _, _, _, k⟩ := h.vivid.affine U hx
    obtain ⟨Y, _, d, -, g, c, -⟩ := k.raise ha.surj
    exact ⟨X', i, s, o, b, m, Y, d, g.vivid.charted, c⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
