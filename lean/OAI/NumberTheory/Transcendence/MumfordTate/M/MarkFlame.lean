module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCusp
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkZone
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkToric
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkProximity
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkLineTrace
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# Deforming the toric detector

Show any extension of the toric shell class to the deformation
has nonzero rational restriction on every fiber in a disk.

The detector is nonzero holomorphically at the central fiber;
by projectivity and the identity theorem, a deformation of the
detector is nonzero over every subdisk; by compact tautness,
the conclusion follows.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Topology Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Cusp Detector Zone TopologicalSpace

namespace Detector
variable {P P' D D' : Type}
  [TopologicalSpace P] [TopologicalSpace D]
  [TopologicalSpace P'] [TopologicalSpace D']
  {R : Detector.Ring P} {R' : Detector.Ring P'} {f : C(P',P)}
  {L : LineBundle R} {L' : LineBundle R'}
  {i : C(D,P)} {j : C(D',P')}
  {t : Test L} {t' : Test L'}

lemma Test.map_detector
    (ρ : RingSh.Map (gm f) R R') (e : ρ.lineMap L = L') (eq : ρ.rawMap t.s = t'.s)
    (k : Good i t.eval) (k' : Good j t'.eval)
    (g : C(D',D)) (comm : ∀ y, f (j y) = i (g y))
    {n m : ℤ} (b : n+1=m) (x : Z D n) :
    (ρ.mapLineOfEq e).H m (k.detector b x) = k'.detector b (restrict g n x) :=
  (Test.square ρ e eq).map_detector k k' g comm b x

end Detector

namespace CuspWitness

variable {α : Type} {r : ℕ} {F : Cube α ⥤ SchFT ℚ[X]}
  {b : Beacon F r} {d : ℚ[X]} {T : SchFT ℚ}

abbrev ambient (T : SchFT ℚ) := T.π.An pt

variable (w : CuspWitness b d T)

abbrev toric : T.X ⟶ Toric.space (r+2) := prod.lift T.π w.x
abbrev line := w.toric.lineMap (Toric.neg (r+2) (r+2))

/-! ## Central detector -/

def algTest : Test w.line := (Toric.test _).pull w.toric.map𝒪 rfl

def alg := w.toric ⁻¹' Toric.boundary (r+2)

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

theorem alg_detector [QC.PSpaceCohom] :
    w.alg_safe.detector (Shell.rise r) w.algZeta ≠ 0 := by
  have : IsFinite w.toric := w.finite
  have : Surjective w.toric := w.surj
  have := PSpace.isIntegral_prod_field ℚ (Fin (r+2))
  have inst (x) := (PSpace.normal_prod_field ℚ (Fin (r+2)) x).2
  let P := Toric.space (r+2)
  let q (x : P) := (P.𝒪.eval _ x ()).comp (prod.fst : P ⟶ _).spSections
  rw [algZeta,
    ← Test.map_detector w.toric.map𝒪 (L' := w.line) rfl rfl (Toric.safe _) w.alg_safe w.algMap (fun _ => rfl)]
  exact (map_ne_zero_iff _ (LineBundle.injective_H_finite q w.toric _ _)).mpr
    (Toric.detector_ne r)

def central : Set (ambient T) := T.π.anSupport pt ⁻¹' w.alg

lemma closed_central : IsClosed w.central :=
  w.alg_closed.preimage (T.π.anSupport pt).continuous

lemma compact_central [IsProjective T.π] : CompactSpace w.central :=
  have : IsProper T.π := IsProjective.isProper T.π
  isCompact_iff_compactSpace.mp w.closed_central.isCompact

def inc : C(w.central,ambient T) := ⟨_,continuous_subtype_val⟩

def toAlg : C(w.central,w.alg) :=
  ⟨fun y => ⟨_,y.prop⟩,((T.π.anSupport pt).continuous.comp continuous_subtype_val).subtype_mk _⟩

def toBoundary := w.algMap.comp w.toAlg

def centralZeta := restrict w.toBoundary r (Toric.shell r).absZeta

def centralTest : Test ((T.π.anUnit pt).lineMap w.line) :=
  w.algTest.pull (T.π.anUnit pt) rfl

lemma central_safe : Good w.inc w.centralTest.eval :=
  Test.good w.closed_central.isClosedEmbedding_subtypeVal fun y hy =>
    have h : IsUnit (w.algTest.s (T.π.anSupport pt y)) :=
      not_not.mp fun e => hy ⟨⟨y,(w.mem_alg _).mpr e⟩,rfl⟩
    h.map ((T.π.anUnit pt) y)

theorem central_detector [QC.PSpaceCohom] [QC.GAGA] [IsProjective T.π] :
    w.central_safe.detector (Shell.rise r) w.centralZeta ≠ 0 := by
  rw [centralZeta, toBoundary, restrict_comp,
    ← Test.map_detector (T.π.anUnit pt) rfl rfl w.alg_safe w.central_safe w.toAlg (fun _ => rfl)]
  exact (map_ne_zero_iff _ (absolute_injective T.π _ _)).mpr w.alg_detector

/-! ## Deformation -/

abbrev snd (T : SchFT ℚ) : Space T ⟶ Sp ℚ[X] := prod.snd

abbrev bundle := (prod.fst : Space T ⟶ T.X).lineMap w.line

def totalTest : Test w.bundle := by
  refine ⟨w.H, ?_⟩
  change (((prod.fst : Space T ⟶ _).lineMap
    (w.toric.lineMap (((prod.snd : Toric.space _ ⟶ _).lineMap (PSpace.O1 _))
      ^ (-(↑(r+2 : ℕ):ℤ)))))⁻¹).Reg _
  rw [zpow_neg, zpow_natCast, ← map_pow, map_inv, map_inv, inv_inv,
      ← MonoidHom.comp_apply w.toric.lineMap, ← Scheme.Hom.comp_lineMap,
      toric, prod.lift_snd, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
  exact w.reg

lemma zero_line : (Cusp.zero T).lineMap w.bundle = w.line := by
  rw [bundle, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    Cusp.zero, prod.lift_fst, Scheme.Hom.id_lineMap]
  rfl

lemma zero_s : (Cusp.zero T).rawMap w.H = w.algTest.s := by
  rw [w.center]
  change _ = w.toric.rawMap (∏ i : Fin (r+2),
    (prod.snd : Toric.space _ ⟶ _).rawMap (PSpace.X i))
  rw [← map_prod, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, toric, prod.lift_snd]

lemma mem_central (y : ambient T) :
    y ∈ w.central ↔ ¬ IsUnit (w.H ((Cusp.zero T).pt y.val).support) := by
  rw [Scheme.pt.support_pt, ← Scheme.Hom.isUnit_rawMap, zero_s]
  exact w.mem_alg _

variable {U V : Opens ℂ}

abbrev total (T : SchFT ℚ) (U : Opens ℂ) := domain (snd T) U

def D (U : Opens ℂ) : Set (total T U) := {y | ¬ IsUnit (w.H y.val.val.support)}

lemma closed_D (U : Opens ℂ) : IsClosed (w.D U) := by
  have c : IsClosed {x | ¬ IsUnit (w.H x)} :=
    have e : {x | ¬ IsUnit (w.H x)} = ((Space T).unitOpen w.H : Set (Space T))ᶜ :=
      Set.ext fun _ => not_congr w.reg.mem_unitOpen.symm
    e.symm ▸ ((Space T).unitOpen w.H).isOpen.isClosed_compl
  exact c.preimage (((base (snd T)).anSupport pt).continuous.comp continuous_subtype_val)

def parameterD (y : w.D U) : U :=
  ⟨_,y.val.prop⟩

def sub (i : V ≤ U) : C(w.D V,w.D U) :=
  ⟨fun y => ⟨Zone.restriction _ i y.val,y.prop⟩,
    ((Zone.restriction _ i).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma proper_parameterD (U : Opens ℂ) [IsProjective T.π] :
    IsProperMap (w.parameterD (U := U)) := by
  have : IsProjective (snd T) := proj_prod T.π
  have : IsProper (snd T) := IsProjective.isProper _
  have h : IsProperMap (parameter (snd T)) :=
    Sp.qLine.symm.isProperMap.comp ((snd T).isProperMap_pt.comp
      ((isClosed_eq (base (snd T)).continuous_pt continuous_const).isClosedEmbedding_subtypeVal
        |>.isProperMap))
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

lemma zero_fst (y : T.X.pt ℂ) :
    (prod.fst : Space T ⟶ T.X).pt ((Cusp.zero T).pt y) = y := by
  rw [← Scheme.pt.pt_comp, Cusp.zero, prod.lift_fst, Scheme.pt.pt_id]

lemma zero_snd (y : T.X.pt ℂ) :
    (snd T).pt ((Cusp.zero T).pt y) = Sp.qLine 0 := by
  rw [← Scheme.pt.pt_comp, snd, Cusp.zero, prod.lift_snd, Scheme.pt.pt_comp,
      show T.π.pt y = pt from Subsingleton.elim ..]
  change (Sp.map (eval₂RingHom (algebraMap ℚ ℚ) 0)).pt (Sp.pt _) = _
  rw [Sp.qLine_map, map_zero]

lemma zero_eq (x : (Space T).pt ℂ) (y : T.X.pt ℂ)
    (h : (prod.fst : Space T ⟶ T.X).pt x = y)
    (e : (snd T).pt x = Sp.qLine 0) :
    (Cusp.zero T).pt y = x :=
  Scheme.pt.ext (prod.hom_ext
    (congrArg Scheme.pt.hom ((zero_fst y).trans h.symm))
    (congrArg Scheme.pt.hom ((zero_snd y).trans e.symm)))

lemma zero_on (T : SchFT ℚ) (hz : 0 ∈ U) :
    On (snd T) T.π (Cusp.zero T) U := by
  intro y
  change Sp.qLine.symm ((snd T).pt ((Cusp.zero T).pt _)) ∈ U
  rwa [zero_snd, Homeomorph.symm_apply_apply]

def centralInc (hz : 0 ∈ U) : C(w.central,w.D U) :=
  ⟨fun y => ⟨Zone.inc _ _ _ (zero_on T hz) y.val,(w.mem_central _).mp y.prop⟩,
    ((Zone.inc _ _ _ (zero_on T hz)).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma inj_centralInc (hz : 0 ∈ U) :
    Function.Injective (w.centralInc hz) := by
  intro y z e
  have h : (Cusp.zero T).pt y.val.val = (Cusp.zero T).pt z.val.val :=
    congrArg (fun x => x.val.val.val) e
  exact Subtype.ext (Subtype.ext (by rw [← zero_fst y.val.val, h, zero_fst]))

lemma central_range (hz : 0 ∈ U) :
    w.parameterD ⁻¹' {(⟨0,hz⟩ : U)} ⊆ Set.range (w.centralInc hz) := by
  intro x hx
  have e : Sp.qLine.symm ((snd T).pt x.val.val.val) = 0 :=
    congrArg Subtype.val (show w.parameterD x = _ from hx)
  let y : ambient T := ⟨(prod.fst : Space T ⟶ T.X).pt x.val.val.val,Subsingleton.elim ..⟩
  have ey : (Cusp.zero T).pt y.val = x.val.val.val :=
    zero_eq _ _ rfl (by rw [← e, Homeomorph.apply_symm_apply])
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

def test (U : Opens ℂ) : Test ((Zone.unit (snd T) U).lineMap w.bundle) :=
  w.totalTest.pull (Zone.unit (snd T) U) rfl

lemma safe (U : Opens ℂ) : Good (w.Dinc U) (w.test U).eval :=
  Test.good (w.closed_D U).isClosedEmbedding_subtypeVal fun y hy =>
    have h : IsUnit (w.H y.val.val.support) :=
      not_not.mp fun e => hy ⟨⟨y,e⟩,rfl⟩
    h.map (Zone.unit (snd T) U y)

namespace Extends

variable [QC.PSpaceCohom] [QC.GAGA] [IsProjective T.π]
  {w} {hz : 0 ∈ U} {x : Z (w.D U) r}

theorem ne_zero (h : w.Extends hz x) :
    (w.safe U).detector (Shell.rise r) x ≠ 0 := by
  let k := zero_on T hz
  have e := pull_unit_line _ _ _ k w.bundle
  rw [zero_line] at e
  have eq := pull_unit_raw _ _ _ k w.H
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
    ((Zone.unit (snd T) V).sections.comp (base (snd T)).spSections)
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
    {w : CuspWitness b d T} {hz : 0 ∈ U} {x : Z (w.D U) r}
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

end CuspWitness

/-! ## Pullback to the cusp -/

namespace CuspWitness

open QProbe

variable {α : Type} {r : ℕ} {F : Cube α ⥤ SchFT ℚ[X]}
  {b : Beacon F r} {d : ℚ[X]} {T : SchFT ℚ}
  (w : CuspWitness b d T)
  {U : Opens ℂ}

local notation "Y" => F.obj Cube.empty

abbrev toSpace := Cusp.map T w.p

lemma probe_mem (x : (Y).X.pt ℂ) {z : ℂ} (hx : (Y).π.pt x = Sp.qLine z) (hz : z ∈ U) :
    (⟨w.toSpace.pt x,Subsingleton.elim ..⟩ : (base (snd T)).An pt) ∈ total T U := by
  change Sp.qLine.symm ((snd T).pt (w.toSpace.pt x)) ∈ U
  rwa [← Scheme.pt.pt_comp, toSpace, Cusp.map, snd, prod.lift_snd, hx,
      Homeomorph.symm_apply_apply]

def probe (U : Opens ℂ) : C((space U).obj Y,w.D U) where
  toFun x := ⟨⟨_,w.probe_mem _ x.prop x.val.2.prop⟩, w.image _⟩
  continuous_toFun := by
    have h : Continuous (fun x : (space U).obj Y => x.val) := continuous_subtype_val
    exact (((w.toSpace.continuous_pt.comp h.fst).subtype_mk _).subtype_mk _).subtype_mk _

def fromFiber {z : ℂ} (hz : z ∈ U) := (w.probe U).comp (incl hz Y)

lemma fromFiber_inj {z : ℂ} (hz : z ∈ U)
    (ht : (Sp.qLine z).toRingHom d ≠ 0) :
    Function.Injective (w.fromFiber hz) :=
  fun x y e => Subtype.ext ((w.bij _ ht).injOn x.prop y.prop
    (congrArg (fun x => x.val.val.val) e))

lemma fromFiber_range {z : ℂ} (hz : z ∈ U)
    (ht : (Sp.qLine z).toRingHom d ≠ 0) :
    w.parameterD ⁻¹' {(⟨z,hz⟩ : U)} ⊆ Set.range (w.fromFiber hz) := by
  intro x hx
  have e : Sp.qLine.symm ((snd T).pt x.val.val.val) = z :=
    congrArg Subtype.val (show w.parameterD x = _ from hx)
  have h : (snd T).pt x.val.val.val = Sp.qLine z := by
    rw [← e, Homeomorph.apply_symm_apply]
  obtain ⟨y,hy,ey⟩ := (w.bij _ ht).surjOn ⟨h,x.prop⟩
  exact ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext (Subtype.ext ey))⟩

lemma center_eq (y : (fiber 0).obj Y) :
    (Cusp.zero T).pt (w.p.pt y.val) = w.toSpace.pt y.val := by
  apply zero_eq
  · erw [← Scheme.pt.pt_comp, toSpace, Cusp.map, prod.lift_fst]
  · erw [← Scheme.pt.pt_comp, toSpace, Cusp.map, snd, prod.lift_snd]
    exact y.prop

def fromCenter : C((fiber 0).obj Y,w.central) where
  toFun y := ⟨⟨w.p.pt y.val,Subsingleton.elim ..⟩,(w.mem_central _).mpr (by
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
    b.anShell.shell.Maps (Toric.shell r) (w.toBoundary.comp w.fromCenter) := by
  intro i y hy
  rw [Beacon.anShell_face, w.faces] at hy
  rw [Toric.shell_face, Toric.coord, PSpace.isUnit_relX]
  change (prod.snd : Toric.space _ ⟶ _)
      (w.toric (w.p y.val.support)) ∉ PSpace.chart i
  rw [← Scheme.Hom.comp_apply, toric, prod.lift_snd]
  exact hy

/-- Flame on the origin space. -/
def Flame (b : Beacon F r) (d : ℚ[X]) {U : Set ℂ}
    (hz : 0 ∈ U) (x : Z ((space U).obj Y) r) : Prop :=
  restrict (incl hz Y) r x = b.anShell.shell.absZeta ∧
  ∀ {z : ℂ} (hu : z ∈ U), (Sp.qLine z).toRingHom d ≠ 0 →
    rat _ r (restrict (incl hu Y) r x) ≠ 0

lemma Flame.res {U V : Set ℂ} {hz : 0 ∈ U} {x : Z ((space U).obj Y) r}
    (h : Flame b d hz x) (i : V ⊆ U) (hv : 0 ∈ V) :
    Flame b d hv (restrict ((QProbe.sub i).app Y).hom r x) := by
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
    have : CompactSpace ((fiber z).obj (F.obj Cube.empty)) :=
      Scheme.Hom.compactSpace_an _ _
    exact hx.fiber_ne ⟨z,hu⟩ (w.fromFiber hu) (w.fromFiber_inj hu ht)
      (w.fromFiber_range hu ht)

end CuspWitness
end OAI.NumberTheory.Transcendence.MumfordTate.M
