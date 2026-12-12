module

public import OAI.NumberTheory.Transcendence.Geo.QC.GAGA
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.An.QLine
import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Analytic continuation over disks

Pull back line-bundle cohomology in a projective family over the line to
an analytic class on the zone over a disk; show restriction to any
sub-disk is injective if the algebraic cohomology is free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace

namespace Zone


def IsBall (U : Opens ℂ) : Prop := ∃ c r, 0 < r ∧ (U : Set ℂ) = Metric.ball c r

lemma IsBall.ne {U : Opens ℂ} (h : IsBall U) : Nonempty U := by
  obtain ⟨c,r,h,e⟩ := h
  exact ⟨⟨c, show c ∈ (U : Set ℂ) from e.symm ▸ Metric.mem_ball_self h⟩⟩

lemma restrict_injective {U V : Opens ℂ} (hU : IsBall U) (hV : IsBall V) (i : V ≤ U) :
    Function.Injective (HolFunc.restrict i) := by
  intro p q e
  obtain ⟨z,hz⟩ := hV.ne.some
  apply HolFunc.eq_of_eventuallyEq p q (⟨z,i hz⟩ : U)
  · obtain ⟨_,_,_,e⟩ := hU
    rw [e]
    exact (convex_ball ..).isPreconnected
  · filter_upwards [V.isOpen.mem_nhds hz] with w hw
    rw [p.fn_of_mem (i hw), q.fn_of_mem (i hw)]
    exact congrArg (fun r : HolFunc V => r ⟨w,hw⟩) e

open Analytic HolRing in
private lemma holEval_res {U V : Opens ℂ} (i : V ≤ U) (p : HolFunc U)
    {A : Type} [CommRing A] [Algebra ℂ A] [HolRing A] (x : A) (hx : value x ∈ V) :
    HolFunc.holEval x hx (HolFunc.restrict i p) = HolFunc.holEval x (i hx) p := by
  rw [HolFunc.holEval_apply, HolFunc.holEval_apply]
  apply op_congr
  filter_upwards [(continuous_apply ()).continuousAt.eventually (V.isOpen.eventually_mem hx)]
    with w hw
  rw [HolFunc.fn_of_mem _ hw, HolFunc.fn_of_mem _ (i hw)]
  rfl

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {M N O : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
  [Module R M] [Module S N] [Module T O]
  {ι : Type} {σ : R →+* S} {τ : R →+* T} {f : M → N} {g : M → O}

private lemma inj_of_basis (b : Module.Basis ι R M) (c : Module.Basis ι S N)
    (u : M →ₛₗ[σ] N) (h : ∀ i, u (b i) = c i)
    (hσ : Function.Injective σ) :
    Function.Injective u := by
  classical
  let v : R →ₛₗ[σ] S := ⟨σ.toAddMonoidHom, σ.map_mul⟩
  have coord (i : ι) : (c.coord i).comp u = v.comp (b.coord i) := by
    apply b.ext
    intro j
    simp [h, Module.Basis.coord_apply, Finsupp.single_apply, v, apply_ite σ]
  intro x y e
  apply b.repr.injective
  ext i
  apply hσ
  change v (b.coord i x) = v (b.coord i y)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← coord,
    LinearMap.comp_apply, LinearMap.comp_apply, e]

private lemma inj_over (hf : IsBC σ f) (hg : IsBC τ g) [Module.Free R M]
    (r : S →+* T) (hr : Function.Injective r)
    (u : N →+ O) (hu : ∀ a x, u (a • x) = r a • u x) (comm : ∀ x, u (f x) = g x) :
    Function.Injective u :=
  let b := Module.Free.chooseBasis R M
  inj_of_basis (hf.basis b) (hg.basis b) (σ := r) ⟨u, hu⟩
    (fun _ => by rw [IsBC.basis_apply, IsBC.basis_apply]; exact comm _) hr

private lemma inj_bc (hf : IsBC σ f) [Module.Free R M]
    (hσ : Function.Injective σ) : Function.Injective f :=
  let b := Module.Free.chooseBasis R M
  inj_of_basis b (hf.basis b) hf.linearMap
    (fun _ => (hf.basis_apply b _).symm) hσ

private lemma free_bc (hf : IsBC σ f) [Module.Free R M] : Module.Free S N :=
  Module.Free.of_basis (hf.basis (Module.Free.chooseBasis R M))

end

section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : RingSh (TopSite X)} {T : RingSh (TopSite Z)}

def peel (f : C(X, Y)) (g : C(Y, Z))
    (φ : RingSh.Map (TopSite.map (g.comp f)) T R) :
    RingSh.Map (TopSite.map f) ((TopSite.map g).pullRing T) R where
  stalk := φ.stalk
  good := Sheets.map_pull_iff.mpr fun x s hs => by
    obtain ⟨t,ht,e⟩ := Sheets.regAt_pull_iff.mp hs
    exact (φ.regAt (x := x) ht).congr ((f.continuous.continuousAt.eventually e).mono
      (fun _ h => congrArg (φ _) h))

lemma line_congr {f f' : C(X, Z)}
    (φ : RingSh.Map (TopSite.map f) T R)
    (φ' : RingSh.Map (TopSite.map f') T R)
    (h : ∀ x, f x = f' x)
    (e : ∀ v, φ.rawMap v = φ'.rawMap v) :
    φ.lineMap = φ'.lineMap := by
  obtain rfl : f = f' := ContinuousMap.ext h
  ext L : 1
  apply LineBundle.ext_unit
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame (f x)
  exact ⟨φ.rawMap u, φ.regAt_lineMap hu, by rw [e]; exact φ'.regAt_lineMap hu,
    (LineBundle.isUnit_apply u _).map (φ x)⟩

end

abbrev pt : (Sp ℚ).pt ℂ := Sp.pt (algebraMap ℚ ℂ)

variable {Y : Scheme.{0}}

/-- Absolute line comparison, injective note. -/
lemma absolute_injective [QC.GAGA] (π : Y ⟶ Sp ℚ) [IsProjective π] (L : Y.Line)
    (n : ℤ) :
    Function.Injective (((π.anUnit pt).mapLine L).H n) := by
  let := L.toMod.scalar π.spSections
  let := ((π.anUnit pt).lineMap L).toMod.scalar (π.ASheaf pt).holScalar
  exact inj_bc ((QC.GAGA.canonical π pt).module ((π.anUnit pt).mapLine L)
    L.fp ((π.anUnit pt).isBC_mapLine L) n) pt.toRingHom.injective

variable (p : Y ⟶ Sp ℚ[X])

abbrev base := p ≫ Sp.map C

def parameter : C((base p).An pt, ℂ) :=
  ⟨fun y => Sp.qLine.symm (p.pt y.val),
    Sp.qLine.symm.continuous.comp (p.continuous_pt.comp continuous_subtype_val)⟩

def domain (U : Set ℂ) := parameter p ⁻¹' U

def incl (U : Set ℂ) : C(domain p U, (base p).An pt) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def restriction {U V : Set ℂ} (h : V ⊆ U) : C(domain p V, domain p U) :=
  ContinuousMap.inclusion (Set.preimage_mono h)

abbrev ring (U : Set ℂ) := (TopSite.map (incl p U)).pullRing ((base p).ASheaf pt)

abbrev rho (U : Set ℂ) := RingSh.Map.pull (TopSite.map (incl p U)) ((base p).ASheaf pt)

abbrev unit (U : Set ℂ) := (rho p U).topComp ((base p).anUnit pt)

def res {U V : Set ℂ} (h : V ⊆ U) :
    RingSh.Map (TopSite.map (restriction p h)) (ring p U) (ring p V) :=
  peel _ _ (rho p V)

lemma line_res {U V : Set ℂ} (h : V ⊆ U) (L : Y.Line) :
    (res p h).lineMap ((unit p U).lineMap L) = (unit p V).lineMap L := by
  rw [← MonoidHom.comp_apply, ← RingSh.Map.topComp_lineMap]
  rw [line_congr ((res p h).topComp (unit p U)) (unit p V) (fun _ => rfl) (fun _ => rfl)]

lemma eval_res {U V : Set ℂ} (h : V ⊆ U) (s : Y.Raw) :
    (res p h).rawMap ((unit p U).rawMap s) = (unit p V).rawMap s := rfl

variable {U V : Opens ℂ}

lemma domain_disk (U : Opens ℂ) :
    domain p U = QC.diskOpens (base p) pt p X U := by
  ext x
  change Sp.qLine.symm (p.pt x.val) ∈ U ↔ x.val.eval (p.spCoord X) ∈ U
  rw [p.eval_spCoord]
  rfl

def scal (U : Opens ℂ) :=
  QC.diskSections (f := p) (U := U) (t := X) (rho p U)
    (fun z => (domain_disk p U).subset z.prop)

lemma res_liesOver (h : V ≤ U) :
    (res p (U := U) (V := V) h).LiesOver (HolFunc.restrict h).toRingHom (scal p U) (scal p V) := by
  apply RingSh.Map.liesOver_of_stalk
  intro z b
  rw [scal, scal, QC.diskSections_apply, QC.diskSections_apply]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, holEval_res]
  rfl

lemma BC [QC.GAGA] [IsProjective p] (h : IsBall U) :
    QC.Comp p (HolFunc.poly U pt.toRingHom) (unit p U) (scal p U) :=
  QC.GAGA.disk (QC.isDiskMap_poly pt.toRingHom U) h rfl (rho p U)
    Topology.IsEmbedding.subtypeVal
    ((Subtype.range_val (s := domain p U)).trans (domain_disk p U))
    (fun _ => Function.bijective_id)

def FreeH (L : Y.Line) (n : ℤ) : Prop :=
  letI := L.toMod.scalar p.spSections
  Module.Free ℚ[X] (L.toMod.H n)

theorem res_injective [QC.GAGA] [IsProjective p] (hU : IsBall U) (hV : IsBall V)
    (h : V ≤ U) (L : Y.Line) (n : ℤ) (fr : FreeH p L n) :
    Function.Injective (((res p (U := U) (V := V) h).mapLineOfEq (line_res p h L)).H n) := by
  let := L.toMod.scalar p.spSections
  let := ((unit p U).lineMap L).toMod.scalar (scal p U)
  let := ((unit p V).lineMap L).toMod.scalar (scal p V)
  have : Module.Free ℚ[X] (L.toMod.H n) := fr
  refine inj_over ((BC p hU).module _ L.fp ((unit p U).isBC_mapLine L) n)
    ((BC p hV).module _ L.fp ((unit p V).isBC_mapLine L) n)
    (HolFunc.restrict h).toRingHom (restrict_injective hU hV h) _
    (ModSh.Map.H_smul _ (res_liesOver p h) n) (fun x => ?_)
  rw [← AddMonoidHom.comp_apply, ← ModSh.Map.comp_H]
  refine DFunLike.congr_fun (ModSh.Map.H_congr _ _ ?_ ?_ n) x
  · exact TopSite.geom_ext fun _ => rfl
  · exact fun _ => rfl

open Limits

lemma proj_prod (π : Y ⟶ Sp ℚ) [IsProjective π] :
    IsProjective (prod.snd : Y ⨯ Sp ℚ[X] ⟶ _) :=
  MorphismProperty.of_isPullback (P := @IsProjective) (Sp.isPullback_rat π (Sp.map C))
    (by infer_instance)

lemma freeH_prod (π : Y ⟶ Sp ℚ) [IsProjective π] (L : Y.Line) (n : ℤ) :
    FreeH prod.snd ((prod.fst : Y ⨯ Sp ℚ[X] ⟶ Y).lineMap L) n := by
  let f : Y ⨯ Sp ℚ[X] ⟶ Y := prod.fst
  let := L.toMod.scalar π.spSections
  let := (f.map𝒪.lineMap L).toMod.scalar (prod.snd : Y ⨯ Sp ℚ[X] ⟶ _).spSections
  have : IsProper π := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  change Module.Free ℚ[X] ((f.map𝒪.lineMap L).toMod.H n)
  exact free_bc ((QC.flatBC (Sp.isPullback_rat π (Sp.map C)) (by
    rw [← algebraMap_eq]
    exact (RingHom.flat_algebraMap_iff ..).mpr (by infer_instance)
    )).module (f.map𝒪.mapLine L) L.qc (f.map𝒪.isBC_mapLine L) n)


/-! ## Pullback to an absolute space -/

section

variable {T : Scheme.{0}} (π : T ⟶ Sp ℚ) (g : T ⟶ Y)

theorem over_abs : g ≫ base p = π := Subsingleton.elim ..

abbrev On (U : Set ℂ) :=
  ∀ x : π.An pt, g.an (over_abs p π g) x ∈ domain p U

variable {U : Set ℂ} (h : On p π g U)

def inc : C(π.An pt, domain p U) :=
  ⟨fun x => ⟨_,h x⟩, (g.continuous_an (over_abs p π g)).subtype_mk _⟩

def pull : RingSh.Map (TopSite.map (inc p π g h)) (ring p U) (π.ASheaf pt) :=
  peel _ _ (g.mapASheaf (over_abs p π g))

lemma pull_unit_raw (s : Y.Raw) :
    (pull p π g h).rawMap ((unit p U).rawMap s) = (π.anUnit pt).rawMap (g.rawMap s) :=
  g.mapASheaf_anRaw (over_abs p π g) _

lemma pull_unit_line (L : Y.Line) :
    (pull p π g h).lineMap ((unit p U).lineMap L) = (π.anUnit pt).lineMap (g.lineMap L) := by
  change _ = (π.anUnit pt).lineMap (g.map𝒪.lineMap L)
  rw [← MonoidHom.comp_apply, ← RingSh.Map.topComp_lineMap, ← MonoidHom.comp_apply,
    ← RingSh.Map.topComp_lineMap]
  refine DFunLike.congr_fun (line_congr _ _ ?_ ?_) _
  · intro z
    exact Scheme.pt.support_pt ..
  · intro v
    exact pull_unit_raw p π g h v

end

end Zone
end OAI.NumberTheory.Transcendence.MumfordTate.M
