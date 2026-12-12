module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Transport
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.An.Affine
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.LocalSystems

/-!
# Scene calibration

Further checks on the meaning of `Premeasurement.Scene.B` and transport along paths:

* The base point spaces really set up the analytic families.
* Transport even admits a local chart description. We give a raw
  criterion including open neighborhoods, trivializations and the germ
  test by restriction of total-space cohomology classes. For this we
  only need stiffness and mild topology on the base.

Compare `Tame.OpenCharts` (there using stronger "good" properties).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.Calibration

open Betti hiding point
open AlgebraicGeometry Premeasurement Set Topology
open scoped unitInterval

/-! ## Local charts -/

section
variable {Y : Type} [TopologicalSpace Y]
variable {S : Scheme.{0}} (L : Cell (SFT S)) (p : C(Y, S.pt ℂ))
variable (R : Type) [Ring R] (n : ℤ)

@[expose] public section

/-- Cohomology on the part lying over an open set. -/
abbrev Total (U : Set Y) := L.probeB (p.restrict U) R n

abbrev value (U : Set Y) (y : Y) (hy : y ∈ U) :
    Total L p R n U →ₗ[R] L.HB (p y) R n :=
  L.evB R n (p.restrict U) ⟨y,hy⟩ rfl

abbrev restrict {U V : Set Y} (i : V ⊆ U) :
    Total L p R n U →ₗ[R] Total L p R n V :=
  L.resB R n _ _ (.inclusion i) (fun _ => rfl)

/-- Charts shrinking inside arbitrary neighborhoods. The chart identifications
themselves come from classes on the chart open. A class over the larger
neighborhood restricts on the chart open to the chart class for its value.
Thus, besides the charts: transitions locally constant; agreement at a
fiber means agreement as germs. -/
def Charts : Prop :=
  ∀ (y : Y) (U : Set Y), IsOpen U → ∀ hy : y ∈ U,
    ∃ (V : Set Y) (hyV : y ∈ V) (i : V ⊆ U)
      (extend : L.HB (p y) R n →ₗ[R] Total L p R n V),
      IsOpen V ∧
      (∀ z hz, Function.Bijective ((value L p R n V z hz) ∘ extend)) ∧
      (∀ m, value L p R n V y hyV (extend m) = m) ∧
      (∀ a, extend (value L p R n U y hy a) = restrict L p R n i a)

lemma value_restrict {U V : Set Y} (i : V ⊆ U) (y : Y) (hy : y ∈ V) (a) :
    value L p R n V y hy (restrict L p R n i a) =
      value L p R n U y (i hy) a :=
  L.evB_resB ..

/-- In particular the chart identifications match the transport. -/
lemma tr_value (h : L.Stiff (SFT.anOver S) p) (U : Set Y)
    (y z : U) (q : Path y z) (a) :
    h.tr R n (.mk (q.map continuous_subtype_val)) (value L p R n U y y.prop a) =
      value L p R n U z z.prop a :=
  h.tr_map_ev R n ⟨_,continuous_subtype_val⟩ (.mk q) a
end

/-! ### Proof

A shrinking `V` of the neighborhood factors through a compact collapsible
space. Then we may use stiffness to build the chart.

This avoids needing the base itself to have collapsible compact
neighborhoods. Use a contraction of a neighborhood N; take compact K
inside it and map a compact cone over K into N.
-/

lemma factor_cone [T2Space Y] [LocallyCompactSpace Y] [StronglyLocallyContractibleSpace Y]
    (y : Y) (U : Set Y) (hu : U ∈ 𝓝 y) :
    ∃ (V : Set Y) (i : V ⊆ U), IsOpen V ∧ y ∈ V ∧
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : CompactSpace T) (_ : T2Space T)
      (f : C(V,T)) (g : C(T,U)) (a : T),
      Collapses a ∧ ∀ v, g (f v) = inclusion i v := by
  obtain ⟨N,⟨hn,cn⟩,hnu⟩ := (contractible_basis y).mem_iff.mp hu
  change N ⊆ U at hnu
  obtain ⟨K,hk,hkn,ck⟩ := LocallyCompactSpace.local_compact_nhds y N hn
  obtain ⟨x,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp cn
  -- Cone as a compact space of paths in N. Initial segments ending earlier
  -- stay in the space and shrink to the constant path.
  let path : C(K × I,C(I,N)) := .curry
    ⟨fun (p : (K × I) × I) => H.symm (p.1.2 * p.2,inclusion hkn p.1.1), by fun_prop⟩
  have path_apply k s t : path (k,s) t = H.symm (s * t,inclusion hkn k) := rfl
  let T := ↥(range path)
  let a : T := ⟨.const I x,(by
    refine ⟨(⟨y,mem_of_mem_nhds hk⟩,0), ContinuousMap.ext fun t => ?_⟩
    rw [path_apply]
    simp)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let V := interior K
  have i : V ⊆ U := interior_subset.trans (hkn.trans hnu)
  let f : C(V,T) :=
    ⟨fun v => ⟨path (inclusion interior_subset v,1),mem_range_self _⟩, by fun_prop⟩
  let g : C(T,U) := ⟨fun p => inclusion hnu (p.val 1), by unfold T; fun_prop⟩
  refine ⟨V,i,isOpen_interior, mem_interior_iff_mem_nhds.mpr hk, T,inferInstance,
    isCompact_iff_compactSpace.mp (isCompact_range path.continuous), inferInstance, f,g,a,?_,?_⟩
  · let clip : C(I × T,C(I,N)) := .curry
      ⟨fun p => p.1.2.val (unitInterval.symm p.1.1 * p.2), by unfold T; fun_prop⟩
    have clips : ∀ z, clip z ∈ range path := by
      rintro ⟨s,_,⟨k,t⟩,rfl⟩
      refine ⟨(k,t * unitInterval.symm s),ContinuousMap.ext fun r => ?_⟩
      change _ = path (k,t) (unitInterval.symm s * r)
      rw [path_apply,path_apply,mul_assoc]
    refine Collapses.iff_exists.mpr ⟨fun z => ⟨_,clips z⟩, clip.continuous.subtype_mk _, ?_, ?_, ?_⟩
    · exact fun z => Subtype.ext (ContinuousMap.ext fun r =>
        congrArg z.val (by simp))
    · rintro ⟨_,⟨k,s⟩,rfl⟩
      refine Subtype.ext (ContinuousMap.ext fun r => ?_)
      change path (k,s) (unitInterval.symm 1 * r) = x
      rw [path_apply]
      simp
    · intro; rfl
  · intro v
    change inclusion hnu (path (inclusion interior_subset v,1) 1) = _
    rw [path_apply,one_mul]
    simp

private lemma bijective_any
    (h : L.Stiff (SFT.anOver S) p)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (g : C(T,Y)) (a : T) (ha : Collapses a)
    (t : T) (z : S.pt ℂ) (e : p (g t) = z) :
    Function.Bijective (L.evB R n (p.comp g) t e) := by
  subst z
  have := ha.contractibleSpace
  let q := PathConnectedSpace.somePath a t
  rw [show ⇑(L.evB R n (p.comp g) t (show _ = p (g t) from rfl)) =
    (h.tr R n (.mk (q.map g.continuous))) ∘ L.evB R n (p.comp g) a rfl from
      (funext <| h.tr_map_ev R n g (.mk q)).symm]
  exact (h.tr ..).bijective.comp (h.bijective R n g a ha rfl)

public lemma charts_of_stiff
    [T2Space Y] [LocallyCompactSpace Y] [StronglyLocallyContractibleSpace Y]
    (h : L.Stiff (SFT.anOver S) p) :
    Charts L p R n := by
  intro y U o hy
  obtain ⟨V,i,o',hy',T,_,_,_,f,g,a,ha,e⟩ := factor_cone y U (o.mem_nhds hy)
  -- Extend first to the cone T
  let j : C(T,Y) := ⟨fun z => g z,g.continuous.subtype_val⟩
  let ev (z) (hz : z ∈ V) : L.probeB (p.comp j) R n ≃ₗ[R] L.HB (p z) R n :=
    .ofBijective _ <| bijective_any L p R n h j a ha (f ⟨z,hz⟩) _
      (congrArg (p.restrict U) (e _))
  let rf := L.resB R n (p.restrict V) (p.comp j) f
    (fun z => congrArg (p.restrict U) (e z))
  let extend := rf.comp (ev y hy').symm.toLinearMap
  have val z hz m :
      value L p R n V z hz (extend m) = ev z hz ((ev y hy').symm m) :=
    L.evB_resB ..
  refine ⟨V,hy',i,extend,o',fun z hz => ?_,fun m => ?_,fun b => ?_⟩
  · rw [show _ ∘ extend = ev z hz ∘ (ev y hy').symm from funext (val z hz)]
    exact (ev z hz).bijective.comp (ev y hy').symm.bijective
  · rw [val,LinearEquiv.apply_symm_apply]
  · let rg := L.resB R n (p.comp j) (p.restrict U) g (fun _ => rfl)
    have eq : ev y hy' (rg b) = value L p R n U y hy b :=
      (L.evB_resB ..).trans (DFunLike.congr_fun (L.evS_congr _ _ _ _ _ _ (e _)) b)
    change rf ((ev y hy').symm _) = _
    rw [← eq, LinearEquiv.symm_apply_apply]
    exact (L.resB_trans ..).trans (DFunLike.congr_fun (L.resB_congr _ _ _ _ _ _ _ _ e) b)

public lemma restrict_trans {U V W : Set Y} (i : W ⊆ V) (j : V ⊆ U) (a) :
    restrict L p R n i (restrict L p R n j a) = restrict L p R n (i.trans j) a :=
  L.resB_trans ..

public lemma restrict_self (U : Set Y) :
    restrict L p R n (Subset.rfl (s := U)) = LinearMap.id :=
  L.resB_id ..

/-- Tests both germs and transitions:
on a small enough open, agreement as germs is agreement of values,
at one (or every) point. Works for all total classes simultaneously. -/
public lemma overlap (h : Charts L p R n) {A B : Set Y}
    (ha : IsOpen A) (hb : IsOpen B) (y : Y) (hy : y ∈ A ∩ B) :
    ∃ (V : Set Y) (i : V ⊆ A) (j : V ⊆ B), IsOpen V ∧ y ∈ V ∧
      ∀ z (hz : z ∈ V) a b,
        value L p R n A z (i hz) a = value L p R n B z (j hz) b ↔
          restrict L p R n i a = restrict L p R n j b := by
  obtain ⟨V,hy',k,e,o,bij,-,res⟩ := h _ _ (ha.inter hb) hy
  refine ⟨V,k.trans inter_subset_left,k.trans inter_subset_right,o,hy',fun z hz a b => ?_⟩
  rw [← value_restrict L p R n (k.trans inter_subset_left) z hz,
    ← value_restrict L p R n (k.trans inter_subset_right) z hz,
    ← restrict_trans L p R n k inter_subset_left,← restrict_trans L p R n k inter_subset_right,
    ← res,← res]
  exact ⟨fun eq => congrArg e ((bij z hz).1 eq), congrArg _⟩

/-! ## Continuation -/

@[expose] public section

variable {T : Type} [TopologicalSpace T]

/-- Sections in the fiber cohomology, varying over a space T, given
locally by restriction from ambient total classes. -/
def Continues (q : C(T,Y)) (m : ∀ t, L.HB (p (q t)) R n) : Prop :=
  ∀ t, ∃ (U : Set Y) (x : Total L p R n U), IsOpen U ∧
    ∀ᶠ t' in 𝓝 t, ∃ h : q t' ∈ U, m t' = value L p R n U (q t') h x

variable (h : L.Stiff (SFT.anOver S) p)

abbrev travel (g : C(I,Y)) :
    L.HB (p (g 0)) R n ≃ₗ[R] L.HB (p (g 1)) R n :=
  h.tr R n (.mk ⟨g,rfl,rfl⟩)

def Parallel (q : C(T,Y)) (m : ∀ t, L.HB (p (q t)) R n) : Prop :=
  ∀ g : C(I,T), travel L p R n h (q.comp g) (m (g 0)) = m (g 1)

variable (c : Charts L p R n)
include c

lemma continues_eq [PreconnectedSpace T] {q : C(T,Y)} {m n'}
    (hm : Continues L p R n q m) (hn : Continues L p R n q n')
    (t : T) (e : m t = n' t) : m = n' := by
  have lc : IsLocallyConstant fun t => m t = n' t := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
    obtain ⟨U,x,o,hx⟩ := hm s
    obtain ⟨V,y,o',hy⟩ := hn s
    obtain ⟨xs,hxs⟩ := hx.self_of_nhds
    obtain ⟨ys,hys⟩ := hy.self_of_nhds
    obtain ⟨W,i,j,w,sw,k⟩ := overlap L p R n c o o' (q s) ⟨xs,ys⟩
    filter_upwards [hx,hy,q.continuous.continuousAt.preimage_mem_nhds (w.mem_nhds sw)]
      with s' ⟨_,e⟩ ⟨_,f⟩ g
    rw [e,f,hxs,hys,k _ g,k _ sw]
  exact funext fun t' => (lc.apply_eq_of_preconnectedSpace t t').mp e

lemma continues_of_parallel [LocallyPathConnectedSpace T] {q : C(T,Y)} {m}
    (hm : Parallel L p R n h q m) : Continues L p R n q m := by
  intro t
  obtain ⟨V,qv,-,ext,o,-,id,-⟩ := c (q t) _ isOpen_univ (mem_univ _)
  let x := ext (m t)
  refine ⟨V,x,o,?_⟩
  filter_upwards [pathComponentIn_mem_nhds
    (q.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds qv))]
  rintro t' ⟨g,hg⟩
  let agrees s := ∃ hv : q s ∈ V, m s = value L p R n V (q s) hv x
  have e : agrees (g 0) := g.source.symm ▸ (⟨qv,(id _).symm⟩ : agrees t)
  obtain ⟨_,e⟩ := e
  rw [← g.target]
  refine ⟨hg _,?_⟩
  let gv : C(I,V) := ⟨_, (q.continuous.comp g.continuous).subtype_mk hg⟩
  erw [← hm g.toContinuousMap,e]
  exact tr_value L p R n h V (gv 0) (gv 1) ⟨gv,rfl,rfl⟩ x

/-- Transport is exactly continuation along the path by local classes. -/
lemma continues_travel (q : C(I,Y)) (x : L.HB (p (q 0)) R n) :
    ∃ m, Continues L p R n q m ∧ m 0 = x ∧ m 1 = travel L p R n h q x ∧
      ∀ m', Continues L p R n q m' → m' 0 = x → m' = m := by
  obtain ⟨a,rfl⟩ := (h.bijective R n q 0 (.interval _) rfl).2 x
  let m t : L.HB (p (q t)) R n := L.evB R n (p.comp q) t rfl a
  have mp : Parallel L p R n h q m :=
    fun g => h.tr_map_ev R n q (.mk ⟨g,rfl,rfl⟩) a
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) 0 1).locallyPathConnectedSpace
  have cm := continues_of_parallel L p R n h c mp
  exact ⟨m,cm,rfl,(mp (.id I)).symm,
    fun _ cm' eq => continues_eq L p R n c cm' cm 0 eq⟩

lemma parallel_iff [LocallyPathConnectedSpace T] (q : C(T,Y)) (m) :
    Parallel L p R n h q m ↔ Continues L p R n q m := by
  refine ⟨continues_of_parallel L p R n h c, fun cm g => ?_⟩
  have cg : Continues L p R n (q.comp g) (fun t => m (g t)) := by
    intro t
    obtain ⟨U,x,o,e⟩ := cm (g t)
    exact ⟨U,x,o,g.continuous.continuousAt.eventually e⟩
  obtain ⟨a,-,-,last,u⟩ := continues_travel L p R n h c (q.comp g) (m (g 0))
  exact ((congrFun (u _ cg rfl) 1).trans last).symm

omit c in
lemma locallyPathConnectedSpace_piece [Geo.SACoord T]
    (A : Set T) (a : Tame.IsPiece A) : LocallyPathConnectedSpace A := by
  obtain ⟨d,e,-⟩ := a.chart
  exact e.isOpenEmbedding.locallyPathConnectedSpace

end

end

/-! ## Point spaces and line coordinates -/

open Polynomial
variable {A : Type} [CommRing A] {n r : ℕ}
variable (S : Scene n r A) (s : A →+* ℂ)

public lemma point_base (z : ℂ) : (Sp.map C).pt (point s z) = Sp.pt s := by
  simp [Sp.map_pt,point]

public lemma coord (z : ℂ) : (point s z).toRingHom X = z := by simp [point]

lemma eq_point (x : Plaque A[X]) (e : (Sp.map C).pt x = Sp.pt s) :
    point s (x.toRingHom X) = x := by
  rw [Sp.map_pt] at e
  have ee := Sp.ptEquiv.symm.injective e
  conv => rhs; rw [← Sp.pt_toRingHom x]
  exact congrArg Sp.pt (Polynomial.ringHom_ext
    (by intro c; simp only [coe_eval₂RingHom,eval₂_C]; exact DFunLike.congr_fun ee.symm c)
    (by simp))

-- Cf. PeriodRelations.Premeasurement.Flame lineHomeo at a specific base.
def lineHomeo : ℂ ≃ₜ (Sp.map C).An (Sp.pt s) where
  toFun z := ⟨_,point_base s z⟩
  invFun x := x.val.toRingHom X
  left_inv := coord s
  right_inv x := Subtype.ext (eq_point s x.val x.prop)
  continuous_toFun := (continuous_point s).subtype_mk _
  continuous_invFun := Sp.continuous_toRingHom continuous_subtype_val _

def familyHomeo (A : Type) [CommRing A] : (Plaque A × ℂ) ≃ₜ Plaque A[X] where
  toFun z := point z.1.toRingHom z.2
  invFun x := ((Sp.map C).pt x,x.toRingHom X)
  left_inv _ := Prod.ext ((point_base _ _).trans (Sp.pt_toRingHom _)) (coord ..)
  right_inv _ := eq_point _ _ (Sp.pt_toRingHom _).symm
  continuous_toFun := continuous_field _ _ continuous_fst continuous_snd
  continuous_invFun :=
    (Sp.map C).continuous_pt.prodMk (Sp.continuous_toRingHom continuous_id _)

public lemma plane_support (z : ℂ) :
    z ∈ S.plane s ↔ (point s z).support ∈ PrimeSpectrum.basicOpen S.d := by
  rw [Sp.complex_support_mem,point,Sp.toRingHom_pt]
  exact S.mem_plane ..

/-- The probe identifies the ordinary part of the line with the ordinary
complex points (at fixed base). -/
public lemma plane_ok :
    ∃ e : S.plane s ≃ₜ {x : (Sp.map C).An (Sp.pt s) //
        x.val.support ∈ PrimeSpectrum.basicOpen S.d},
      ∀ z, (e z).val.val = probe s _ z :=
  ⟨(lineHomeo s).subtype (plane_support S s), fun _ => rfl⟩

/-- Likewise for the whole family. -/
public lemma family_ok :
    ∃ e : S.FieldPts ≃ₜ {x : Plaque A[X] // x.support ∈ PrimeSpectrum.basicOpen S.d},
      ∀ z, (e z).val = S.lineProbe z :=
  ⟨(familyHomeo A).subtype (fun _ => plane_support S _ _), fun _ => rfl⟩

open CategoryTheory

/-- Reading `probeB` when the base is taken over a field.
Literally a topological pullback even with the relative analytic spaces. -/
public lemma relative_probe {X : Scheme.{0}} (W : SFT X)
    {B : Scheme.{0}} (π : X ⟶ B) (s : B.pt ℂ)
    {T : Type} [TopologicalSpace T] (q : C(T, X.pt ℂ)) (h : ∀ t, π.pt (q t) = s) :
    ∃ e : ((SFT.anProbe q).obj W) ≃ₜ {z : (W.π ≫ π).An s × T //
        W.π.an (π' := π) rfl z.1 = ⟨q z.2,h _⟩},
      ∀ z, ((e z).val.1.val,(e z).val.2) = z.val := by
  have hy (z : (SFT.anProbe q).obj W) : W.π.pt z.val.1 = q z.val.2 := z.prop
  exact ⟨{
    toFun := fun z => ⟨(⟨z.val.1,(congrArg π.pt (hy z)).trans (h _)⟩,z.val.2),
      Subtype.ext (hy z)⟩
    invFun := fun z => ⟨(z.val.1.val,z.val.2),congrArg Subtype.val z.prop⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        change Continuous (fun z : {a : W.X.pt ℂ × T // W.π.pt a.1 = q a.2} => z.val.1)
        exact continuous_subtype_val.fst
      · change Continuous (fun z : {a : W.X.pt ℂ × T // W.π.pt a.1 = q a.2} => z.val.2)
        exact continuous_subtype_val.snd
    continuous_invFun := (continuous_subtype_val.fst.subtype_val.prodMk
      continuous_subtype_val.snd).subtype_mk _
    }, fun _ => rfl⟩

/-- For analytification over a field, finite type check. -/
public lemma line_finite_type :
    IsSFT (Sp.map (C : A →+* A[X])) ∧
    ∀ W : SchFT A[X], IsSFT (W.π ≫ Sp.map C) := by
  have : IsSFT (Sp.map (C : A →+* A[X])) := (SFT.aff A A[X]).sft
  exact ⟨this, fun _ => inferInstance⟩

/-! ## Charts on the line and in a family -/

variable (R : Type) [Ring R]

public lemma plane_charts [StiffGeometry] :
    Charts S.cell (probe s (S.plane s)) R r := by
  have : IsOpen (S.plane s) := Curves.isOpen_U _
  have lc := this.locallyCompactSpace
  have := (BettiRegular.normed.isOpen this).slc
  exact charts_of_stiff _ _ _ _ (S.stiff s)

variable [Algebra ℚ A] [Algebra.FiniteType ℚ A] [AnRegular]

lemma plaque_spaces :
    BettiRegular (Plaque A) ∧ LocallyCompactSpace (Plaque A) := by
  let π := Sp.map (algebraMap ℚ A)
  have : IsSFT π := (SFT.aff ℚ A).sft
  let q := Sp.pt (algebraMap ℚ ℂ)
  let e : π.An q ≃ₜ Plaque A := (Tame.Semantics.absolute_an π).homeomorph _
  have reg : BettiRegular (π.An q) := (SFT.aff ℚ A).bettiRegular q
  refine ⟨reg.homeomorph e, ?_⟩
  -- Cf. PeriodRelations.FinitePlaces.TestCharts.locallyCompactSpace_An for arbitrary schemes.
  obtain ⟨k,_,a,w,ha⟩ := exists_isClosedImmersion_affineSpace π
  exact (((AffineSpace.anHomeomorph k q).isClosedEmbedding.comp
      (a.isClosedEmbedding_an w)).comp e.symm.isClosedEmbedding).locallyCompactSpace

public lemma family_charts [StiffGeometry] :
    Charts S.cell S.lineProbe R r := by
  have o : IsOpen S.fieldSet := by
    have e : S.fieldSet = {z | S.d.eval₂ z.1.toRingHom z.2 ≠ 0} :=
      Set.ext fun _ => S.mem_plane ..
    rw [e]
    exact isOpen_ne_fun (continuous_eval _ _ continuous_fst continuous_snd _) continuous_const
  obtain ⟨reg,lc⟩ := plaque_spaces (A := A)
  have := reg.t2
  have := o.locallyCompactSpace
  have := ((reg.prod BettiRegular.normed).isOpen o).slc
  exact charts_of_stiff _ _ _ _ S.field_stiff

/-- Availability of calibration inputs (use assembly). -/
@[expose] public def Background : Prop := StiffGeometry ∧ AnRegular

omit [AnRegular] in
public theorem proveBackground : StiffGeometry → AnRegular → Background :=
  And.intro

end OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.Calibration
