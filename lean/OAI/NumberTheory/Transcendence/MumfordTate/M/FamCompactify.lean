module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedCube
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.PD.Equations

/-!
# Extending families as normal crossings diagrams

Main result (`NcfBase.compactify`): extend a projective SNC family,
defined over the ordinary locus of a pointed projective curve (here
over ℚ), to a projective normal crossings pair. We also show how such
a pair gives a cube of normal crossings families.

These steps apply in particular to the measuring curve recipe.
-/

public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

open Scheme.Hom Scheme.IdealSheafData

variable {S T X U : Scheme.{0}} {ι κ : Type}
  {D : S.IdealSheafData}

section

variable [Fintype ι] {s : S ⟶ T} {m : ι → ℕ}
  {f : X ⟶ S} {V : ι → X.IdealSheafData} {E : κ → X.IdealSheafData}

lemma Ncf.dense_ordinary (h : Ncf s D m f V) :
    Dense {x | f x ∉ D.support} := by
  have c : (D.comap f).IsCartier := by
    rw [h.divisor]
    exact isCartier_prod fun i _ ↦ (h.snc.isCartier i).pow _
  have := c.dense_compl
  rw [support_comap] at this
  exact this

namespace NcfPair

private lemma sncAt (h : NcfPair s D m f V E) (x : X) (hx : f x ∉ D.support) :
    f.SNCAt x E := by
  have : Finite κ := h.relSNC.finite
  exact (snc_iff_on _).mp h.relSNC x hx

/-- Any stratum of horizontals is a normal crossings family,
with vertical labels induced from those of the original family. -/
lemma stratum (h : NcfPair s D m f V E)
    {j : U ⟶ X} [IsClosedImmersion j] (a : Set κ) (hk : j.ker = ⨆ i : a, E i.val) :
    Ncf s D m (j ≫ f) (fun i ↦ (V i).comap j) where
  shape := h.ncf.shape
  snc := by
    rw [Category.assoc]
    exact h.snc.stratum_range (i := j) (e := fun p : a ↦ Sum.inr p.val)
      (m := Sum.inl) (Sum.inr_injective.comp Subtype.val_injective)
      Sum.inl_injective (fun _ _ ↦ Sum.inr_ne_inl) hk
  divisor := by simp [comap_comp,h.ncf.divisor]
  smooth y hy :=
    ((h.sncAt (j y) hy).stratum_range (e := fun p : a ↦ p.val) Subtype.val_injective
      (Function.injective_of_subsingleton (Empty.elim (C := κ)))
      (fun _ b ↦ Empty.elim b) hk).smoothAt

open Cube

lemma diagram {K : Cube κ ⥤ SFT S}
    {V : ι → (K.obj empty).X.IdealSheafData} {E : κ → (K.obj empty).X.IdealSheafData}
    (h : NcfPair s D m (K.obj empty).π V E) (c : IsClosedCube K E)
    (p : IsProjective (K.obj empty).π) :
    NcfDiagram s D m K (fun a i ↦ (V i).comap (K.map (stop a)).hom) where
  shape := h.ncf.shape
  ncf a := by
    have := c.closed (stop a)
    rw [← (K.map (stop a)).over]
    exact h.stratum a.unop (c.ker_stop _)
  projective a := by
    have := c.closed (stop a)
    rw [← (K.map (stop a)).over]
    exact IsProjective.comp_isClosedImmersion ..
  comap g i := by rw [← comap_comp, ← SFT.comp_hom, ← K.map_comp]; rfl

lemma closedCube {Y : SFT S} {V : ι → Y.X.IdealSheafData} {E : κ → Y.X.IdealSheafData}
    (h : NcfPair s D m Y.π V E) (p : IsProjective Y.π) :
    NcfDiagram s D m (Y.closedCube E)
      (fun a i ↦ (V i).comap ((Y.closedCube E).map (stop a)).hom) :=
  diagram h (Y.isClosedCube E) p

end NcfPair

end

/-- Closed-cube structure is preserved under base change. -/
lemma _root_.OAI.NumberTheory.Transcendence.Cube.IsClosedCube.baseChange
    {K : Cube κ ⥤ SFT S} {E : κ → (K.obj Cube.empty).X.IdealSheafData}
    {K' : Cube κ ⥤ SFT T} {u : T ⟶ S}
    (c : Cube.IsClosedCube K E) (b : SFT.CartNat u K' K) :
    Cube.IsClosedCube K' (fun i ↦ (E i).comap (b.app Cube.empty).hom) where
  cartesian ab ac bd cd ha hd :=
    SFT.Cart.isPullback (c.cartesian ab ac bd cd ha hd)
      (b.comm ab) (b.comm ac) (b.comm bd) (b.comm cd)
  axis i := MorphismProperty.of_isPullback (b.comm _).pb (c.axis i)
  ker_axis i := by
    have := c.axis i
    rw [← c.ker_axis, ker_of_closed_pullback (b.comm (Cube.stop (.one i))).pb.flip]

namespace NcfBase

/-- A dense open extension of a proper family over an open is cartesian. -/
lemma isPullback_of_dense_open {j : T ⟶ X} {f : X ⟶ S} {q : T ⟶ U} {u : U ⟶ S}
    [IsOpenImmersion j] [IsOpenImmersion u] [IsSeparated f] [IsProper q]
    (dj : DenseRange j) (e : j ≫ f = q ≫ u) : IsPullback j q f u := by
  let i := pullback.lift _ _ e
  have : IsProper (i ≫ pullback.snd ..) := by rw [pullback.lift_snd]; infer_instance
  have : IsProper i := .of_comp _ (pullback.snd ..)
  have : IsOpenImmersion (i ≫ pullback.fst ..) := by rw [pullback.lift_fst]; infer_instance
  have : IsOpenImmersion i := .of_comp _ (pullback.fst ..)
  have : IsDominant (i ≫ pullback.fst ..) := by rw [pullback.lift_fst]; exact ⟨dj⟩
  have : IsDominant i := .of_comp_of_isOpenImmersion _ (pullback.fst ..)
  have : IsIso i :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,inferInstance⟩
  exact .of_iso_pullback ⟨e⟩ (asIso i) (pullback.lift_fst ..) (pullback.lift_snd ..)

lemma range_of_pullback
    {j : T ⟶ X} {f : X ⟶ S} {q : T ⟶ U} {u : U ⟶ S} [IsOpenImmersion u]
    (pb : IsPullback j q f u) (ord : D.support.compl = u.opensRange) (x : X) :
    x ∈ Set.range j ↔ f x ∉ D.support := by
  have r : Set.range j = f ⁻¹' Set.range u := by
    simpa using Scheme.image_preimage_eq_of_isPullback pb.flip Set.univ
  change _ ↔ f x ∈ D.support.compl
  rw [r,ord]
  rfl

variable {k : Type} [Field k] [CharZero k]
    {s : S ⟶ Sp k} {u : U ⟶ S} [IsOpenImmersion u]

/-- Given an SNC extension on a curve, decompose the puncture pullback
and package as an NCF pair. -/
lemma promote (h : NcfBase s D) (ord : D.support.compl = u.opensRange)
    {j : T ⟶ X} {f : X ⟶ S} {q : T ⟶ U} (pb : IsPullback j q f u) [Fintype ι]
    {V : ι → X.IdealSheafData} {E : κ → X.IdealSheafData}
    (snc : (f ≫ s).SNC (Sum.elim E V))
    (sncU : q.SNC (fun i ↦ (E i).comap j))
    (ir : ∀ i, IsIrreducible ((V i).support : Set X))
    (cover : ∀ x : X, x ∈ Set.range j ↔ ∀ i, x ∉ (V i).support) :
    ∃ m, NcfPair s D m f V E := by
  have sncV : (f ≫ s).SNC V := snc.restrict Sum.inr_injective
  have princ (x : X) : ∃ a, (D.comap f).stalk x = Ideal.span {a} := by
    obtain ⟨a,_,ha⟩ := (h.snc.sncAt (f x)).principal ()
    rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton]
    exact ⟨_,rfl⟩
  have supp : ((D.comap f).support : Set X) = ⋃ i, ((V i).support : Set X) := by
    ext x
    rw [support_comap, ← not_iff_not, Set.mem_iUnion, not_exists]
    exact (range_of_pullback pb ord x).symm.trans (cover x)
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback pb.flip inferInstance
  have good (x : X) (hx : f x ∉ D.support) : f.SNCAt x E := by
    obtain ⟨y,rfl⟩ := (range_of_pullback pb ord x).mpr hx
    apply SNCAt.of_open
    rw [pb.w]
    exact (sncU.postcomp u).sncAt y
  have := sncU.finite
  obtain ⟨m,pos,divisor⟩ := sncV.exists_decomposition ir _ princ supp
  refine ⟨m, ⟨⟨h,pos,fun i z ↦ ?_⟩,sncV,divisor,fun x hx ↦ (good x hx).smoothAt⟩,
    ?_, (snc_iff_on _).mpr good⟩
  · rw [← map_natCast ((Sp k).ptOs z).toRingHom]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pos i).ne')).map _
  · convert snc.restrict (Equiv.sumComm ι κ).injective using 1
    funext i; cases i <;> rfl

/-- A projective normal crossings extension of a family with boundary,
with a map to an ambient scheme. -/
structure Extension (s : S ⟶ Sp k) (D : S.IdealSheafData)
    (u : U ⟶ S) (Y : SFT U) (p : Y.X ⟶ X) (B : κ → Y.X.IdealSheafData) where
  Z : SFT S
  projective : IsProjective Z.π
  n : ℕ
  m : Fin n → ℕ
  V : Fin n → Z.X.IdealSheafData
  E : κ → Z.X.IdealSheafData
  ncf : NcfPair s D m Z.π V E
  j : SFT.Cart u Y Z
  comap (i) : (E i).comap j.hom = B i
  g : Z.X ⟶ X
  comm : j.hom ≫ g = p

/-- Extend the ordinary family of closed subschemes of X. -/
theorem compactify [Resolution] {s : S ⟶ Sp ℚ} [IsProjective s]
    (h : NcfBase s D) (ord : D.support.compl = u.opensRange)
    (x : X ⟶ Sp ℚ) [IsProjective x]
    {Y : SFT U} (p : Y.X ⟶ X) (closed : IsClosedImmersion (prod.lift p Y.π))
    {B : κ → Y.X.IdealSheafData} (snc : Y.π.SNC B) :
    Nonempty (Extension s D u Y p B) := by
  let j := prod.lift p Y.π ≫ prod.map (𝟙 _) u
  let f := (prod.snd : X ⨯ S ⟶ _) ≫ s
  have : IsOpenImmersion (prod.map (𝟙 X) u) :=
    MorphismProperty.of_isPullback (.of_prod_snd_with_id ..) inferInstance
  have : IsImmersion j := by unfold j; infer_instance
  have : IsProjective (prod.snd : X ⨯ S ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat x s) inferInstance
  have : IsQuasiProjective f := IsProjective.isQuasiProjective _
  have : Smooth s := h.snc.smooth
  obtain ⟨M,q,hq,E,he,sncM⟩ := Resolution.resolveExt j f B (by
    rw [Subsingleton.elim (j ≫ f) (Y.π ≫ u ≫ s)]
    exact snc.postcomp _)
  have : IsProper (prod.snd : X ⨯ U ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat x (u ≫ s)) (IsProjective.isProper x)
  have : IsProper Y.π := by rw [← prod.lift_snd p Y.π]; infer_instance
  have := hq.projective
  have := IsProjective.isProper (q ≫ prod.snd)
  have pb : IsPullback M.j Y.π (q ≫ prod.snd) u :=
    isPullback_of_dense_open M.dense (by
      rw [← Category.assoc, hq.comm]
      simp [j])
  rw [Subsingleton.elim M.π ((q ≫ prod.snd) ≫ s)] at sncM
  obtain ⟨m,ncf⟩ := h.promote ord pb sncM
    (by rw [funext he]; exact snc) M.irreducible M.range
  have : IsSFT (q ≫ prod.snd) := {}
  exact ⟨{
    Z := ⟨M.Y,q ≫ prod.snd⟩
    projective := IsProjective.comp _ _
    n := M.n
    m := m
    V := M.V
    E := E
    ncf := ncf
    j := ⟨M.j,pb⟩
    comap := he
    g := q ≫ prod.fst
    comm := show M.j ≫ q ≫ prod.fst = p by
      rw [← Category.assoc, hq.comm]
      simp [j] }⟩

end NcfBase

end AlgebraicGeometry
