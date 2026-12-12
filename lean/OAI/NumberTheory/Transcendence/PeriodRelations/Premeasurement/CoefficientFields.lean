module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Families
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkFlame
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Neighborhoods
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
-- proof-only private helper lemmas from Zone (BC)
import all OAI.NumberTheory.Transcendence.MumfordTate.M.MarkZone
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkLineTrace


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Topology Polynomial TopologicalSpace

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open MumfordTate.M

/-- Fixing the complex embedding. -/
class Oriole (k₀ : Type) [Field k₀] where
  embedding : k₀ →+* ℂ

variable {k₀ : Type} [Field k₀] [Oriole k₀]
local notation "emb" => Oriole.embedding (k₀ := k₀)
local notation "cp" => Sp.pt emb

namespace OrderedWords

open MumfordTate.M.Zone (peel line_congr IsBall restrict_injective)
-- private helpers accessed in proofs below

abbrev az (y : (Sp k₀[X]).pt ℂ) : ℂ := y.toRingHom X

lemma az_point (z : ℂ) : az (point emb z) = z := by simp [az, point]
lemma point_over (z : ℂ) : (Sp.map C).pt (point emb z) = cp := by
  simp [point, Sp.map_pt]

def lineHomeo : (Sp.map C).An cp ≃ₜ ℂ where
  toFun y := az y.val
  invFun z := ⟨_,point_over z⟩
  left_inv y := by
    apply Subtype.ext
    change Sp.pt _ = y.val
    have h := y.prop
    rw [Sp.map_pt] at h
    conv => rhs; rw [← Sp.pt_toRingHom y.val]
    apply congrArg Sp.pt
    apply Polynomial.ringHom_ext
    · intro c
      rw [coe_eval₂RingHom, eval₂_C]
      exact (DFunLike.congr_fun (Sp.ptEquiv.symm.injective h) c).symm
    · simp [az]
  right_inv := az_point
  continuous_toFun := Sp.continuous_toRingHom continuous_subtype_val _
  continuous_invFun := (continuous_point emb).subtype_mk _

variable {Y : Scheme.{0}}

/-- Absolute line comparison, injective note. -/
lemma absolute_injective [QC.GAGA] (π : Y ⟶ Sp k₀) [IsProjective π] (L : Y.Line)
    (n : ℤ) :
    Function.Injective (((π.anUnit cp).mapLine L).H n) := by
  let := L.toMod.scalar π.spSections
  let := ((π.anUnit cp).lineMap L).toMod.scalar (π.ASheaf cp).holScalar
  exact MumfordTate.M.Zone.inj_bc ((QC.GAGA.canonical π cp).module ((π.anUnit cp).mapLine L)
    L.fp ((π.anUnit cp).isBC_mapLine L) n) (cp).toRingHom.injective

variable (p : Y ⟶ Sp k₀[X])

abbrev base := p ≫ Sp.map C

def parameter : C((base p).An cp, ℂ) :=
  ⟨fun y => az (p.pt y.val),
    Sp.continuous_toRingHom (p.continuous_pt.comp continuous_subtype_val) _⟩

def domain (U : Set ℂ) := parameter p ⁻¹' U

def incl (U : Set ℂ) : C(domain p U, (base p).An cp) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def restriction {U V : Set ℂ} (h : V ⊆ U) : C(domain p V, domain p U) :=
  ContinuousMap.inclusion (Set.preimage_mono h)

abbrev ring (U : Set ℂ) := (TopSite.map (incl p U)).pullRing ((base p).ASheaf cp)

abbrev rho (U : Set ℂ) := RingSh.Map.pull (TopSite.map (incl p U)) ((base p).ASheaf cp)

abbrev unit (U : Set ℂ) := (rho p U).topComp ((base p).anUnit cp)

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
    domain p U = QC.diskOpens (base p) cp p X U := by
  ext x
  change az (p.pt x.val) ∈ U ↔ x.val.eval (p.spCoord X) ∈ U
  rw [p.eval_spCoord]

def scal (U : Opens ℂ) :=
  QC.diskSections (f := p) (U := U) (t := X) (rho p U)
    (fun z => (domain_disk p U).subset z.prop)

lemma res_liesOver (h : V ≤ U) :
    (res p (U := U) (V := V) h).LiesOver (HolFunc.restrict h).toRingHom (scal p U) (scal p V) := by
  apply RingSh.Map.liesOver_of_stalk
  intro z b
  rw [scal, scal, QC.diskSections_apply, QC.diskSections_apply]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MumfordTate.M.Zone.holEval_res]
  rfl

lemma BC [QC.GAGA] [IsProjective p] (h : IsBall U) :
    QC.Comp p (HolFunc.poly U (cp).toRingHom) (unit p U) (scal p U) :=
  QC.GAGA.disk (QC.isDiskMap_poly (cp).toRingHom U) h rfl (rho p U)
    Topology.IsEmbedding.subtypeVal
    ((Subtype.range_val (s := domain p U)).trans (domain_disk p U))
    (fun _ => Function.bijective_id)

def FreeH (L : Y.Line) (n : ℤ) : Prop :=
  let := L.toMod.scalar p.spSections
  Module.Free k₀[X] (L.toMod.H n)

theorem res_injective [QC.GAGA] [IsProjective p] (hU : IsBall U) (hV : IsBall V)
    (h : V ≤ U) (L : Y.Line) (n : ℤ) (fr : FreeH p L n) :
    Function.Injective (((res p (U := U) (V := V) h).mapLineOfEq (line_res p h L)).H n) := by
  let := L.toMod.scalar p.spSections
  let := ((unit p U).lineMap L).toMod.scalar (scal p U)
  let := ((unit p V).lineMap L).toMod.scalar (scal p V)
  have : Module.Free k₀[X] (L.toMod.H n) := fr
  refine MumfordTate.M.Zone.inj_over ((BC p hU).module _ L.fp ((unit p U).isBC_mapLine L) n)
    ((BC p hV).module _ L.fp ((unit p V).isBC_mapLine L) n)
    (HolFunc.restrict h).toRingHom (restrict_injective hU hV h) _
    (ModSh.Map.H_smul _ (res_liesOver p h) n) (fun x => ?_)
  rw [← AddMonoidHom.comp_apply, ← ModSh.Map.comp_H]
  refine DFunLike.congr_fun (ModSh.Map.H_congr _ _ ?_ ?_ n) x
  · exact TopSite.geom_ext fun _ => rfl
  · exact fun _ => rfl

open Limits

omit [Oriole k₀] in
lemma proj_prod (π : Y ⟶ Sp k₀) [IsProjective π] :
    IsProjective (pullback.snd _ _ : pullback π (Sp.map C) ⟶ _) :=
  MorphismProperty.of_isPullback (P := @IsProjective) (IsPullback.of_hasPullback π (Sp.map C))
    (by infer_instance)

omit [Oriole k₀] in
lemma freeH_prod (π : Y ⟶ Sp k₀) [IsProjective π] (L : Y.Line) (n : ℤ) :
    FreeH (pullback.snd _ _) ((pullback.fst _ _ : pullback π (Sp.map C) ⟶ Y).lineMap L) n := by
  let f : pullback π (Sp.map C) ⟶ Y := pullback.fst _ _
  let := L.toMod.scalar π.spSections
  let := (f.map𝒪.lineMap L).toMod.scalar (pullback.snd _ _ : pullback π (Sp.map C) ⟶ _).spSections
  have : IsProper π := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  change Module.Free k₀[X] ((f.map𝒪.lineMap L).toMod.H n)
  exact MumfordTate.M.Zone.free_bc ((QC.flatBC (IsPullback.of_hasPullback π (Sp.map C)) (by
    rw [← algebraMap_eq]
    exact (RingHom.flat_algebraMap_iff ..).mpr (by infer_instance)
    )).module (f.map𝒪.mapLine L) L.qc (f.map𝒪.isBC_mapLine L) n)

/-! ## Pullback to an absolute space -/

section

variable {T : Scheme.{0}} (π : T ⟶ Sp k₀) (g : T ⟶ Y)

variable (hg : g ≫ base p = π)

abbrev On (U : Set ℂ) :=
  ∀ x : π.An cp, g.an hg x ∈ domain p U

variable {U : Set ℂ} (h : On p π g hg U)

def inc : C(π.An cp, domain p U) :=
  ⟨fun x => ⟨_,h x⟩, (g.continuous_an hg).subtype_mk _⟩

def pull : RingSh.Map (TopSite.map (inc p π g hg h)) (ring p U) (π.ASheaf cp) :=
  peel _ _ (g.mapASheaf hg)

lemma pull_unit_raw (s : Y.Raw) :
    (pull p π g hg h).rawMap ((unit p U).rawMap s) = (π.anUnit cp).rawMap (g.rawMap s) :=
  g.mapASheaf_anRaw hg _

lemma pull_unit_line (L : Y.Line) :
    (pull p π g hg h).lineMap ((unit p U).lineMap L) = (π.anUnit cp).lineMap (g.lineMap L) := by
  change _ = (π.anUnit cp).lineMap (g.map𝒪.lineMap L)
  rw [← MonoidHom.comp_apply, ← RingSh.Map.topComp_lineMap, ← MonoidHom.comp_apply,
    ← RingSh.Map.topComp_lineMap]
  refine DFunLike.congr_fun (line_congr _ _ ?_ ?_) _
  · intro z
    exact Scheme.pt.support_pt ..
  · intro v
    exact pull_unit_raw p π g hg h v

end

variable (p : Y ⟶ Sp k₀[X])

lemma point_az (x : (base p).An cp) :
    p.pt x.val = point emb (az (p.pt x.val)) :=
  congrArg Subtype.val (lineHomeo.symm_apply_apply (p.an (π := base p) rfl x)).symm

lemma proper_parameter [IsProper p] :
    IsProperMap (parameter p) :=
  lineHomeo.isProperMap.comp (p.isProperMap_an rfl)

end OrderedWords

namespace DoBC

variable {Y Z W : Scheme.{0}}

private lemma viaEq (u : Y ⟶ Z) (L : Z.Line) (n : ℤ)
    (L' : Y.Line) (e : u.lineMap L = L')
    (h : Function.Injective ((u.map𝒪.mapLineOfEq e).H n)) :
    Function.Injective ((u.map𝒪.mapLine L).H n) := by
  subst L'
  exact h

lemma via (u : Y ⟶ Z) (v : Z ⟶ W) (L : W.Line) (n : ℤ)
    (a : Function.Injective ((v.map𝒪.mapLine L).H n))
    (b : Function.Injective ((u.map𝒪.mapLine (v.map𝒪.lineMap L)).H n)) :
    Function.Injective (((u ≫ v).map𝒪.mapLine L).H n) := by
  have e : (u ≫ v).lineMap L = u.map𝒪.lineMap (v.map𝒪.lineMap L) := by
    rw [Scheme.Hom.comp_lineMap]; rfl
  apply viaEq _ _ _ _ e
  intro x y h
  apply a
  apply b
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← ModSh.Map.comp_H]
  rw [ModSh.Map.H_congr ((u.map𝒪.mapLine (v.map𝒪.lineMap L)).comp (v.map𝒪.mapLine L))
    ((u ≫ v).map𝒪.mapLineOfEq e) (TopSite.geom_ext fun _ => rfl)]
  · exact h
  · intro s
    exact (DFunLike.congr_fun (Scheme.Hom.comp_rawMap u v) s).symm

end DoBC

variable [CharZero k₀]

open MumfordTate.M.Zone (IsBall)
open CuspBase MumfordTate.M.Detector OrderedWords

namespace CuspWitnessK

variable {α : Type} {r : ℕ} {F : Cube α ⥤ SchFT k₀[X]}
  {b : Beacon F r} {d : k₀[X]} {T : SchFT k₀}

abbrev ambient (T : SchFT k₀) := T.π.An cp

variable (w : CuspWitnessK b d T)

abbrev toric : T.X ⟶ Toric.space (r+2) := prod.lift (T.π ≫ Sp.map (algebraMap ℚ k₀)) w.x
abbrev line := w.toric.lineMap (Toric.neg (r+2) (r+2))

/-! ## Central detector -/

def algTest : Test w.line := (Toric.test _).pull w.toric.map𝒪 rfl

def alg := w.toric ⁻¹' Toric.boundary (r+2)

section
omit [Oriole k₀]

lemma alg_closed : IsClosed w.alg :=
  have h := (Toric.closed_inc (r+2)).isClosed_range
  have h' : IsClosed (Toric.boundary (r+2)) := by
    rw [← Subtype.range_val (s := Toric.boundary (r+2))]; exact h
  h'.preimage w.toric.continuous

lemma mem_alg (y : T.X) : y ∈ w.alg ↔ ¬ IsUnit (w.algTest.s y) :=
  not_congr (w.toric.isUnit_rawMap (Toric.test _).s y).symm

def algInc : C(w.alg,T.X) := ⟨_,continuous_subtype_val⟩

def algMap : C(w.alg,Toric.boundary (r+2)) :=
  ⟨fun y => ⟨_,y.prop⟩,(w.toric.continuous.comp continuous_subtype_val).subtype_mk _⟩

def algZeta := restrict w.algMap r (Toric.shell r).absZeta

lemma alg_safe : Good w.algInc w.algTest.eval :=
  Test.good w.alg_closed.isClosedEmbedding_subtypeVal fun y hy =>
    not_not.mp fun h => hy ⟨⟨y,(w.mem_alg y).mpr h⟩,rfl⟩

theorem toric_inj (L : (Toric.space (r+2)).Line) (n : ℤ) :
    Function.Injective ((w.toric.map𝒪.mapLine L).H n) := by
  let u := prod.lift T.π w.x
  let v := prod.map (Sp.map (algebraMap ℚ k₀)) (𝟙 (PSpace (Fin (r+2))))
  have : w.toric = u ≫ v := prod.hom_ext (by simp [toric, u, v]) (by simp [toric, u, v])
  rw [this]
  let π : Toric.space (r+2) ⟶ Sp ℚ := prod.fst
  let ρ : Sp k₀ ⨯ PSpace (Fin (r+2)) ⟶ Sp k₀ := prod.fst
  apply DoBC.via u v L n
  · let := L.toMod.scalar π.spSections
    let := (v.map𝒪.lineMap L).toMod.scalar ρ.spSections
    have : IsProper π := by unfold π Toric.space; infer_instance
    have := QuasiCompact.compactSpace_of_compactSpace π
    have := quasiSeparatedSpace_of_quasiSeparated π
    have pb : IsPullback v ρ π (Sp.map (algebraMap ℚ k₀)) :=
      (IsPullback.of_prod_fst_with_id ..).flip
    exact MumfordTate.M.Zone.inj_bc ((QC.flatBC pb ((RingHom.flat_algebraMap_iff ..).mpr
      (by infer_instance))).module (v.map𝒪.mapLine L) L.qc (v.map𝒪.isBC_mapLine L) n)
      (algebraMap ℚ k₀).injective
  · have : IsFinite u := w.finite
    have : Surjective u := w.surj
    have := PSpace.isIntegral_prod_field k₀ (Fin (r+2))
    have inst (x) := (PSpace.normal_prod_field k₀ (Fin (r+2)) x).2
    exact LineBundle.injective_H_finite (fun x =>
      ((Sp k₀ ⨯ PSpace (Fin (r+2))).𝒪.eval _ x ()).comp (ρ.spSections.comp (algebraMap ℚ k₀))) u _ _

theorem alg_detector [QC.PSpaceCohom] :
    w.alg_safe.detector (Shell.rise r) w.algZeta ≠ 0 := by
  rw [algZeta,
    ← Test.map_detector w.toric.map𝒪 (L' := w.line) rfl rfl (Toric.safe _) w.alg_safe w.algMap (fun _ => rfl)]
  exact (map_ne_zero_iff _ (w.toric_inj _ _)).mpr
    (Toric.detector_ne r)

end

def central : Set (ambient T) := T.π.anSupport cp ⁻¹' w.alg

lemma closed_central : IsClosed w.central :=
  w.alg_closed.preimage (T.π.anSupport cp).continuous

lemma compact_central [IsProjective T.π] : CompactSpace w.central :=
  have : IsProper T.π := IsProjective.isProper T.π
  isCompact_iff_compactSpace.mp w.closed_central.isCompact

def inc : C(w.central,ambient T) := ⟨_,continuous_subtype_val⟩

def toAlg : C(w.central,w.alg) :=
  ⟨fun y => ⟨_,y.prop⟩,((T.π.anSupport cp).continuous.comp continuous_subtype_val).subtype_mk _⟩

def toBoundary := w.algMap.comp w.toAlg

def centralZeta := restrict w.toBoundary r (Toric.shell r).absZeta

def centralTest : Test ((T.π.anUnit cp).lineMap w.line) :=
  w.algTest.pull (T.π.anUnit cp) rfl

lemma central_safe : Good w.inc w.centralTest.eval :=
  Test.good w.closed_central.isClosedEmbedding_subtypeVal fun y hy =>
    have h : IsUnit (w.algTest.s (T.π.anSupport cp y)) :=
      not_not.mp fun e => hy ⟨⟨y,(w.mem_alg _).mpr e⟩,rfl⟩
    h.map ((T.π.anUnit cp) y)

theorem central_detector [QC.PSpaceCohom] [QC.GAGA] [IsProjective T.π] :
    w.central_safe.detector (Shell.rise r) w.centralZeta ≠ 0 := by
  rw [centralZeta, toBoundary, restrict_comp,
    ← Test.map_detector (T.π.anUnit cp) rfl rfl w.alg_safe w.central_safe w.toAlg (fun _ => rfl)]
  exact (map_ne_zero_iff _ (absolute_injective T.π _ _)).mpr w.alg_detector

/-! ## Deformation -/

abbrev snd (T : SchFT k₀) : Space T ⟶ Sp k₀[X] := pullback.snd _ _

abbrev bundle := (pullback.fst _ _ : Space T ⟶ T.X).lineMap w.line

def totalTest : Test w.bundle := by
  refine ⟨w.H, ?_⟩
  change (((pullback.fst _ _ : Space T ⟶ _).lineMap
    (w.toric.lineMap (((prod.snd : Toric.space _ ⟶ _).lineMap (PSpace.O1 _))
      ^ (-(↑(r+2 : ℕ):ℤ)))))⁻¹).Reg _
  rw [zpow_neg, zpow_natCast, ← map_pow, map_inv, map_inv, inv_inv,
      ← MonoidHom.comp_apply w.toric.lineMap, ← Scheme.Hom.comp_lineMap,
      toric, prod.lift_snd, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
  exact w.reg

omit [Oriole k₀] in
lemma zero_line : (CuspBase.zero T).lineMap w.bundle = w.line := by
  rw [bundle, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    CuspBase.zero, pullback.lift_fst, Scheme.Hom.id_lineMap]
  rfl

omit [Oriole k₀] in
lemma zero_s : (CuspBase.zero T).rawMap w.H = w.algTest.s := by
  rw [w.center]
  change _ = w.toric.rawMap (∏ i : Fin (r+2),
    (prod.snd : Toric.space _ ⟶ _).rawMap (PSpace.X i))
  rw [← map_prod, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, toric, prod.lift_snd]

lemma mem_central (y : ambient T) :
    y ∈ w.central ↔ ¬ IsUnit (w.H ((CuspBase.zero T).pt y.val).support) := by
  rw [Scheme.pt.support_pt, ← Scheme.Hom.isUnit_rawMap, zero_s]
  exact w.mem_alg _

variable {U V : Opens ℂ}

abbrev total (T : SchFT k₀) (U : Opens ℂ) := domain (snd T) U

def D (U : Opens ℂ) : Set (total T U) := {y | ¬ IsUnit (w.H y.val.val.support)}

section
omit [CharZero k₀]

lemma closed_D (U : Opens ℂ) : IsClosed (w.D U) := by
  have c : IsClosed {x | ¬ IsUnit (w.H x)} :=
    have e : {x | ¬ IsUnit (w.H x)} = ((Space T).unitOpen w.H : Set (Space T))ᶜ :=
      Set.ext fun _ => not_congr w.reg.mem_unitOpen.symm
    e.symm ▸ ((Space T).unitOpen w.H).isOpen.isClosed_compl
  exact c.preimage (((base (snd T)).anSupport cp).continuous.comp continuous_subtype_val)

def parameterD (y : w.D U) : U :=
  ⟨_,y.val.prop⟩

def sub (i : V ≤ U) : C(w.D V,w.D U) :=
  ⟨fun y => ⟨OrderedWords.restriction _ i y.val,y.prop⟩,
    ((OrderedWords.restriction _ i).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma proper_parameterD (U : Opens ℂ) [IsProjective T.π] :
    IsProperMap (w.parameterD (U := U)) := by
  have : IsProjective (snd T) := proj_prod T.π
  have : IsProper (snd T) := IsProjective.isProper _
  have h : IsProperMap (parameter (snd T)) :=
    proper_parameter _
  exact (h.restrictPreimage U).comp
    (w.closed_D U).isClosedEmbedding_subtypeVal.isProperMap

lemma t2_D (U : Opens ℂ) [IsProjective T.π] : T2Space (w.D U) := by
  have : IsProjective (snd T) := proj_prod T.π
  have : IsProper (snd T) := IsProjective.isProper _
  have : IsSeparated (base (snd T)) := by unfold base; infer_instance
  infer_instance

lemma near [IsProjective T.π] (z : U) (O : Set (w.D U)) (ho : IsOpen O)
    (h : w.parameterD ⁻¹' {z} ⊆ O) :
    ∃ V, IsBall V ∧ z.val ∈ V ∧ ∃ i : V ≤ U, Set.range (w.sub i) ⊆ O := by
  have hf := (w.proper_parameterD U).isClosedMap.eventually_nhds_fiber z
    (fun _ hx => ho.eventually_mem (h hx))
  obtain ⟨ε,hp,hε⟩ := Metric.mem_nhds_iff.mp hf
  obtain ⟨δ,hd,hi⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds z.prop)
  refine ⟨⟨Metric.ball z.val (min ε δ), Metric.isOpen_ball⟩,
    ⟨_,_,lt_min hp hd,rfl⟩, Metric.mem_ball_self (lt_min hp hd),
    (Metric.ball_subset_ball (min_le_right ..)).trans hi, ?_⟩
  rintro _ ⟨x,rfl⟩
  have hlt : dist (w.parameterD x).val z.val < min ε δ := (w.parameterD x).prop
  exact hε (lt_min_iff.mp hlt).1 _ rfl

omit [Oriole k₀] in
lemma zero_fst (y : T.X.pt ℂ) :
    (pullback.fst _ _ : Space T ⟶ T.X).pt ((CuspBase.zero T).pt y) = y := by
  rw [← Scheme.pt.pt_comp, CuspBase.zero, pullback.lift_fst, Scheme.pt.pt_id]

lemma zero_snd (y : T.X.pt ℂ) (hy : T.π.pt y = cp) :
    (snd T).pt ((CuspBase.zero T).pt y) = point emb 0 := by
  rw [← Scheme.pt.pt_comp, snd, CuspBase.zero, pullback.lift_snd, Scheme.pt.pt_comp,
      hy, point_eval, map_zero]

lemma zero_eq (x : (Space T).pt ℂ) (y : T.X.pt ℂ) (hy : T.π.pt y = cp)
    (h : (pullback.fst _ _ : Space T ⟶ T.X).pt x = y)
    (e : (snd T).pt x = point emb 0) :
    (CuspBase.zero T).pt y = x :=
  Scheme.pt.ext (pullback.hom_ext
    (congrArg Scheme.pt.hom ((zero_fst y).trans h.symm))
    (congrArg Scheme.pt.hom ((zero_snd y hy).trans e.symm)))

omit [Oriole k₀] in
lemma fst_over (T : SchFT k₀) :
    (pullback.fst _ _ : Space T ⟶ T.X) ≫ T.π = base (snd T) :=
  pullback.condition

omit [Oriole k₀] in
lemma zero_over (T : SchFT k₀) : zero T ≫ base (snd T) = T.π := by
  rw [← fst_over, ← Category.assoc, zero, pullback.lift_fst, Category.id_comp]

lemma zero_on (T : SchFT k₀) (hz : 0 ∈ U) :
    On (snd T) T.π (CuspBase.zero T) (zero_over T) U := by
  intro y
  change az ((snd T).pt ((CuspBase.zero T).pt _)) ∈ U
  rwa [zero_snd _ y.prop, az_point]

end

def centralInc (hz : 0 ∈ U) : C(w.central,w.D U) :=
  ⟨fun y => ⟨OrderedWords.inc _ _ _ _ (zero_on T hz) y.val,(w.mem_central _).mp y.prop⟩,
    ((OrderedWords.inc _ _ _ _ (zero_on T hz)).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma inj_centralInc (hz : 0 ∈ U) :
    Function.Injective (w.centralInc hz) := by
  intro y z e
  have h : (CuspBase.zero T).pt y.val.val = (CuspBase.zero T).pt z.val.val :=
    congrArg (fun x => x.val.val.val) e
  exact Subtype.ext (Subtype.ext (by rw [← zero_fst y.val.val, h, zero_fst]))

lemma central_range (hz : 0 ∈ U) :
    w.parameterD ⁻¹' {(⟨0,hz⟩ : U)} ⊆ Set.range (w.centralInc hz) := by
  intro x hx
  have e : az ((snd T).pt x.val.val.val) = 0 :=
    congrArg Subtype.val (show w.parameterD x = _ from hx)
  let y : ambient T := (pullback.fst _ _ : Space T ⟶ T.X).an (fst_over T) x.val.val
  have ey : (CuspBase.zero T).pt y.val = x.val.val.val :=
    zero_eq _ _ y.prop rfl (by rw [← e]; exact point_az _ _)
  exact ⟨⟨y,(w.mem_central y).mpr (ey.symm ▸ x.prop)⟩,
    Subtype.ext (Subtype.ext (Subtype.ext ey))⟩

def Extends (hz : 0 ∈ U) (x : Z (w.D U) r) : Prop :=
  IsBall U ∧ restrict (w.centralInc hz) r x = w.centralZeta

theorem exists_extends [IsProjective T.π] :
    ∃ U : Opens ℂ, ∃ hz : 0 ∈ U, ∃ x, w.Extends hz x := by
  have := w.compact_central
  have := w.t2_D ⊤
  have hz : 0 ∈ (⊤ : Opens ℂ) := trivial
  obtain ⟨O,ho,h,H⟩ := Betti.extend_compact ℤ (w.centralInc hz)
    ((w.centralInc hz).continuous.isClosedEmbedding (w.inj_centralInc hz)).isEmbedding r w.centralZeta
  obtain ⟨V,hb,hv,i,hi⟩ := w.near ⟨0,hz⟩ O ho ((w.central_range hz).trans h)
  obtain ⟨x,hx⟩ := H (w.sub i) (w.centralInc hv) rfl hi
  exact ⟨V,hv,x,hb,hx⟩

def Dinc (U : Opens ℂ) : C(w.D U,total T U) := ⟨_,continuous_subtype_val⟩

def test (U : Opens ℂ) : Test ((OrderedWords.unit (snd T) U).lineMap w.bundle) :=
  w.totalTest.pull (OrderedWords.unit (snd T) U) rfl

lemma safe (U : Opens ℂ) : Good (w.Dinc U) (w.test U).eval :=
  Test.good (w.closed_D U).isClosedEmbedding_subtypeVal fun y hy =>
    have h : IsUnit (w.H y.val.val.support) :=
      not_not.mp fun e => hy ⟨⟨y,e⟩,rfl⟩
    h.map (OrderedWords.unit (snd T) U y)

namespace Extends

variable [QC.PSpaceCohom] [QC.GAGA] [IsProjective T.π]
  {w} {hz : 0 ∈ U} {x : Z (w.D U) r}

theorem ne_zero (h : w.Extends hz x) :
    (w.safe U).detector (Shell.rise r) x ≠ 0 := by
  let k := zero_on T hz
  have e := pull_unit_line _ _ _ _ k w.bundle
  rw [zero_line] at e
  have eq := pull_unit_raw _ _ _ _ k w.H
  rw [zero_s] at eq
  intro van
  apply w.central_detector
  rw [← h.2, ← Test.map_detector _ e _ (w.safe U) w.central_safe (w.centralInc hz)
    (fun _ => rfl), van, map_zero]
  exact eq

theorem restrict_ne (h : w.Extends hz x) (i : V ≤ U) (hV : IsBall V) :
    rat (w.D V) r (restrict (w.sub i) r x) ≠ 0 := by
  have : IsProjective (snd T) := proj_prod T.π
  apply (w.safe V).detector_ne (Shell.rise r)
    ((OrderedWords.unit (snd T) V).sections.comp ((base (snd T)).spSections.comp (algebraMap ℚ k₀)))
  rw [← Test.map_detector _ (line_res (snd T) i w.bundle) _ (w.safe U) (w.safe V) (w.sub i)
    (fun _ => rfl)]
  · exact (map_ne_zero_iff _ (res_injective _ h.1 hV i w.bundle _ (freeH_prod T.π w.line _))).mpr
      h.ne_zero
  · rfl

end Extends

lemma rat_restrict {J K : Type} [TopologicalSpace J] [TopologicalSpace K]
    (f : C(K,J)) (n : ℤ) (x : Z J n) :
    rat K n (restrict f n x) = (Betti.sheafMap ℚ f).H n (rat J n x) :=
  Shell.Hsq ((Betti.theoryPost (Int.castAddHom ℚ)).naturality (TopCat.ofHom f).op).symm x

theorem Extends.fiber_ne [QC.PSpaceCohom] [QC.GAGA] [IsProjective T.π]
    {w : CuspWitnessK b d T} {hz : 0 ∈ U} {x : Z (w.D U) r}
    (h : w.Extends hz x) (z : U)
    {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : C(K,w.D U)) (hf : Function.Injective f)
    (hr : w.parameterD ⁻¹' {z} ⊆ Set.range f) :
    rat K r (restrict f r x) ≠ 0 := by
  rw [rat_restrict]
  intro van
  have := w.t2_D U
  obtain ⟨O,ho,hfO,hO⟩ := Betti.zero_near_compact ℚ f (f.continuous.isClosedEmbedding hf).isEmbedding
    r (rat _ r x) van
  obtain ⟨V,hV,_,i,hi⟩ := w.near z O ho (hr.trans hfO)
  apply h.restrict_ne i hV
  rw [rat_restrict]
  exact hO _ hi

end CuspWitnessK

/-! ## Pullback to the cusp -/

namespace CuspWitnessK

open FiniteMeasurement.Margin (space fiber)
open FiniteMeasurement

variable {α : Type} {r : ℕ} {F : Cube α ⥤ SchFT k₀[X]}
  {b : Beacon F r} {d : k₀[X]} {T : SchFT k₀}
  (w : CuspWitnessK b d T)
  {U : Opens ℂ}

local notation "Y" => F.obj Cube.empty

abbrev toSpace := CuspBase.map T w.p w.over

section
omit [CharZero k₀]

lemma probe_mem (x : (Y).X.pt ℂ) {z : ℂ} (hx : (Y).π.pt x = point emb z) (hz : z ∈ U) :
    (⟨w.toSpace.pt x,by
       rw [base, Scheme.pt.pt_comp, ← Scheme.pt.pt_comp (f := w.toSpace),
         toSpace, CuspBase.map, snd, pullback.lift_snd, hx, point_over]⟩ : (base (snd T)).An cp) ∈ total T U := by
  change az ((snd T).pt (w.toSpace.pt x)) ∈ U
  rwa [← Scheme.pt.pt_comp, toSpace, CuspBase.map, snd, pullback.lift_snd, hx,
      az_point]

def probe (U : Opens ℂ) : C((space emb U).obj Y,w.D U) where
  toFun x := ⟨⟨_,w.probe_mem _ x.prop x.val.2.prop⟩, w.image _⟩
  continuous_toFun := by
    have hx : Continuous (fun x : (space emb U).obj Y => (x.val : (Y).X.pt ℂ × U)) :=
      continuous_subtype_val
    exact (((w.toSpace.continuous_pt.comp
      hx.fst).subtype_mk _).subtype_mk _).subtype_mk _

def fromFiber {z : ℂ} (hz : z ∈ U) := (w.probe U).comp (Margin.incl emb hz Y)

lemma fromFiber_inj {z : ℂ} (hz : z ∈ U)
    (ht : (point emb z).toRingHom d ≠ 0) :
    Function.Injective (w.fromFiber hz) :=
  fun x y e => Subtype.ext ((w.bij _ ht).injOn x.prop y.prop
    (congrArg (fun x => x.val.val.val) e))

lemma fromFiber_range {z : ℂ} (hz : z ∈ U)
    (ht : (point emb z).toRingHom d ≠ 0) :
    w.parameterD ⁻¹' {(⟨z,hz⟩ : U)} ⊆ Set.range (w.fromFiber hz) := by
  intro x hx
  have e : az ((snd T).pt x.val.val.val) = z :=
    congrArg Subtype.val (show w.parameterD x = _ from hx)
  have h : (snd T).pt x.val.val.val = point emb z := by
    rw [← e]; exact point_az _ _
  obtain ⟨y,hy,ey⟩ := (w.bij _ ht).surjOn ⟨h,x.prop⟩
  exact ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext (Subtype.ext ey))⟩

lemma p_center (y : (fiber emb 0).obj Y) : T.π.pt (w.p.pt y.val) = cp := by
  erw [← Scheme.pt.pt_comp, w.over, Scheme.pt.pt_comp, show (Y).π.pt y.val = point emb 0 from y.prop,
    point_over]

lemma center_eq (y : (fiber emb 0).obj Y) :
    (CuspBase.zero T).pt (w.p.pt y.val) = w.toSpace.pt y.val := by
  apply zero_eq _ _ (w.p_center y)
  · erw [← Scheme.pt.pt_comp, toSpace, CuspBase.map, pullback.lift_fst]
  · erw [← Scheme.pt.pt_comp, toSpace, CuspBase.map, snd, pullback.lift_snd]
    exact y.prop

end

def fromCenter : C((fiber emb 0).obj Y,w.central) where
  toFun y := ⟨⟨w.p.pt y.val,w.p_center y⟩,(w.mem_central _).mpr (by
    dsimp only
    rw [w.center_eq]
    exact w.image _)⟩
  continuous_toFun :=
    ((w.p.continuous_pt.comp continuous_subtype_val).subtype_mk _).subtype_mk _

lemma fromFiber_zero (hz : 0 ∈ U) :
    w.fromFiber hz = (w.centralInc hz).comp w.fromCenter :=
  ContinuousMap.ext fun y =>
    Subtype.ext (Subtype.ext (Subtype.ext (w.center_eq y).symm))

lemma fromCenter_maps :
    (anShell emb b).shell.Maps (Toric.shell r) (w.toBoundary.comp w.fromCenter) := by
  intro i y hy
  rw [anShell_face, w.faces] at hy
  rw [Toric.shell_face, Toric.coord, PSpace.isUnit_relX]
  change (prod.snd : Toric.space _ ⟶ _)
      (w.toric (w.p y.val.support)) ∉ PSpace.chart i
  rw [← Scheme.Hom.comp_apply, toric, prod.lift_snd]
  exact hy

/-- Flame on the origin space. -/
def Flame (b : Beacon F r) (d : k₀[X]) {U : Set ℂ}
    (hz : 0 ∈ U) (x : Z ((space emb U).obj Y) r) : Prop :=
  restrict (Margin.incl emb hz Y) r x = (anShell emb b).shell.absZeta ∧
  ∀ {z : ℂ} (hu : z ∈ U), (point emb z).toRingHom d ≠ 0 →
    rat _ r (restrict (Margin.incl emb hu Y) r x) ≠ 0

omit [CharZero k₀] in
lemma Flame.res {U V : Set ℂ} {hz : 0 ∈ U} {x : Z ((space emb U).obj Y) r}
    (h : Flame b d hz x) (i : V ⊆ U) (hv : 0 ∈ V) :
    Flame b d hv (restrict ((Margin.sub emb i).app Y).hom r x) := by
  constructor
  · rw [← restrict_comp]
    exact h.1
  · intro z hu ht
    rw [← restrict_comp]
    exact h.2 (i hu) ht

include w in
theorem exists_flame [QC.PSpaceCohom] [QC.GAGA] [IsProjective T.π]
    [IsProjective (F.obj Cube.empty).π] :
    ∃ U : Set ℂ, U ∈ 𝓝 0 ∧ ∃ hz : 0 ∈ U, ∃ x, Flame b d hz x := by
  obtain ⟨U,hz,x,hx⟩ := w.exists_extends
  refine ⟨U,U.isOpen.mem_nhds hz,hz,restrict (w.probe U) r x,?_,?_⟩
  · rw [← restrict_comp, ← fromFiber, fromFiber_zero, restrict_comp,
        hx.2, centralZeta, ← restrict_comp]
    exact Shell.restrict_zeta _ _ _ w.fromCenter_maps
  · intro z hu ht
    rw [← restrict_comp]
    have : IsProper (F.obj Cube.empty).π := IsProjective.isProper _
    have : CompactSpace ((fiber emb z).obj (F.obj Cube.empty)) :=
      Scheme.Hom.compactSpace_an _ _
    exact hx.fiber_ne ⟨z,hu⟩ (w.fromFiber hu) (w.fromFiber_inj hu ht)
      (w.fromFiber_range hu ht)

end CuspWitnessK
end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
