module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoEngine
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# The algebraic pencil over ℂ

Recall that the PL argument itself needed only topology. For the
weight argument about punctured pencils, we recover the algebraic
structure. We need a smooth quasi-projective model, with projective
fiber models, smooth over good parameters. After deleting any
finite set of fibers, we still have an algebraic model.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily

open Set Topology Pencil

variable {F : Farm} (G : TameFamily F)

local notation "base" => Sp.pt (RingHom.id ℂ)

structure Canvas where
  X : SchFT ℂ
  smooth : Smooth X.π
  quasi : IsQuasiProjective X.π
  point : C(X.ratPt,G.total)
  emb : IsEmbedding point
  image : range point = G.packet.Z G.s univ
  T : ℂ → SchFT ℂ
  projective (z) : IsProjective (T z).π
  regular (z) : line G.s z ∈ G.good → Smooth (T z).π
  inc (z) : T z ⟶ X
  inc_emb (z) : IsEmbedding (point.comp ((inc z).an base))
  inc_image (z) : range (point.comp ((inc z).an base)) = G.f ⁻¹' {line G.s z}

variable {G} {X : SchFT ℂ}

private def castPt (m : X.X ⟶ G.S.X) : C(X.ratPt,G.total) :=
  ⟨fun x => ⟨m.pt x.1,Subsingleton.elim ..⟩,
    (m.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩

private lemma cast_canvas {V : Scheme.{0}}
    (m : X.X ⟶ G.S.X) (u : G.S.X ⟶ V) (t : V.pt ℂ)
    (sq : IsPullback m X.π u t.hom) :
    IsEmbedding (castPt m) ∧
      ∀ y : G.total, y ∈ range (castPt m) ↔ u.pt y.1 = t := by
  let e := sq.anHomeomorph (show t.hom.pt base = t from
    Scheme.pt.ext (by change Sp.map _ ≫ t.hom = _; rw [Sp.map_id,Category.id_comp]))
  refine ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp
    (show IsEmbedding (Subtype.val ∘ e) from .comp .subtypeVal e.isEmbedding), ?_⟩
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x).2
  · intro h
    obtain ⟨x,hx⟩ := e.surjective ⟨y.1,h⟩
    replace hx := congrArg Subtype.val hx
    exact ⟨x,Subtype.ext hx⟩

private lemma rational_test {U : Set X.X} (o : IsOpen U)
    (h : ∀ x : X.ratPt, x.1.support ∈ U) (x : X.X) : x ∈ U := by
  by_contra hx
  obtain ⟨y,hy⟩ := SFT.exists_ratPt_mem ⟨x,hx⟩ o.isClosed_compl.isLocallyClosed
  exact hy (h y)

open Limits

private lemma space {X₀ : SchFT ℚ} (g : G.S.X ⟶ X₀.X) (t : X₀.X.pt ℂ) :
    ∃ (Y : SchFT ℂ) (m : Y.X ⟶ G.S.X), IsPullback m Y.π g t.hom := by
  have : IsSFT (g ≫ X₀.π) := Subsingleton.elim G.S.π (g ≫ X₀.π) ▸ G.S.sft
  have := IsSFT.of_comp g X₀.π
  exact ⟨⟨_,pullback.snd g t.hom⟩, _, .of_hasPullback g t.hom⟩

variable (G)

lemma canvas_exists : Nonempty G.Canvas := by
  obtain ⟨P,V,g,v,e,c,_,_,closed,sm,eq,sq,smg⟩ := G.algebraic
  have proj := G.parameter_projective P g closed
  have : IsQuasiProjective ((g ≫ v) ≫ V.π) :=
    Subsingleton.elim G.S.π ((g ≫ v) ≫ V.π) ▸ G.quasi
  have qp := IsQuasiProjective.of_comp (g ≫ v) V.π
  let t := c.symm G.s
  let k (z : ℂ) := e.symm (line G.s z)
  have kz z : (k z).hom ≫ v = t.hom := by
    have h : v.pt (k z) = t := c.injective (by
      rw [← sq]
      simp [k,t]; rfl)
    exact congrArg Scheme.pt.hom h

  obtain ⟨X,m,b⟩ := space (g ≫ v) t
  choose T i bi using fun z => space g (k z)
  have sqi z : i z ≫ (g ≫ v) = (T z).π ≫ t.hom := by
    rw [← Category.assoc,(bi z).w,Category.assoc,kz]
  let j z : T z ⟶ X :=
    ⟨b.lift _ _ (sqi z),b.lift_snd ..⟩
  have point z : (castPt m).comp ((j z).an base) = castPt (i z) := by
    have h : (j z).hom ≫ m = i z := b.lift_fst ..
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    change m.pt ((j z).hom.pt x.1) = (i z).pt x.1
    rw [← Scheme.pt.pt_comp,h]
  obtain ⟨em,image⟩ := cast_canvas _ _ _ b
  have im z : range (castPt (i z)) = G.f ⁻¹' {line G.s z} := by
    ext x
    rw [(cast_canvas _ _ _ (bi z)).2,mem_preimage,eq]
    exact e.eq_symm_apply
  refine ⟨{
    X := X
    smooth := MorphismProperty.of_isPullback b sm
    quasi := MorphismProperty.of_isPullback b qp
    point := castPt m
    emb := em
    image := ?_
    T := T
    projective z := MorphismProperty.of_isPullback (bi z) proj
    regular := ?_
    inc := j
    inc_emb z := by rw [point]; exact (cast_canvas _ _ _ (bi z)).1
    inc_image z := by rw [point,im]
  }⟩
  · ext x
    rw [image, Scheme.pt.pt_comp]
    change v.pt (g.pt x.1) = t ↔ (G.f x).1 = G.s ∧ (G.f x).2 ∈ (@univ ℂ)
    rw [eq,sq]
    simp only [mem_univ,and_true]
    exact c.eq_symm_apply
  · intro z hz
    rw [Scheme.Hom.smooth_iff_forall_smoothAt]
    have o : IsOpen {x | (T z).π.SmoothAt x} :=
      isOpen_iff_mem_nhds.mpr fun _ => Scheme.Hom.SmoothAt.eventually
    refine rational_test o fun x => ?_
    have h : G.f (castPt (i z) x) = line G.s z :=
      mem_preimage.mp ((im z).subset (mem_range_self x))
    exact (smg _ (h.symm ▸ hz)).baseChange (bi z)

namespace Canvas

variable {G} (D : G.Canvas)

lemma closed (z) : IsClosed (range (D.inc z).hom) := by
  have := D.projective z
  have : IsProper ((D.inc z).hom ≫ D.X.π) := by
    rw [(D.inc z).over]
    exact IsProjective.isProper _
  have := IsProper.of_comp (D.inc z).hom D.X.π
  exact (D.inc z).hom.isClosedMap.isClosed_range

lemma mem_closed (z) (x : D.X.ratPt) :
    x.1.support ∈ range (D.inc z).hom ↔ G.f (D.point x) = line G.s z := by
  change _ ↔ D.point x ∈ G.f ⁻¹' {line G.s z}
  rw [← (D.inc z).ratPt_mem_range, ← D.inc_image, ContinuousMap.coe_comp,
    range_comp, D.emb.injective.mem_set_image]
  rfl

/-- Delete finitely many pencil fibers. -/
def punctured {J : Set ℂ} (h : J.Finite) : D.X.X.Opens :=
  ⟨(⋃ z ∈ J, range (D.inc z).hom)ᶜ,
    (h.isClosed_biUnion fun z _ => D.closed z).isOpen_compl⟩

variable {J : Set ℂ} (h : J.Finite)

abbrev punct := D.X.openSub (D.punctured h)
abbrev j : D.punct h ⟶ D.X := D.X.openImm _
abbrev openPoint := D.point.comp ((D.j h).an base)

lemma open_emb : IsEmbedding (D.openPoint h) :=
  D.emb.comp ((D.j h).isEmbedding_an base)

lemma mem_punctured (x : D.X.ratPt) :
    x.1.support ∈ D.punctured h ↔ (G.f (D.point x)).2 ∉ J := by
  change x.1.support ∉ (⋃ z ∈ J, range (D.inc z).hom) ↔ _
  simp only [mem_iUnion,mem_closed]
  apply not_congr
  constructor
  · rintro ⟨z,zj,e⟩
    rw [e]; exact zj
  · exact fun j => ⟨_,j,Prod.ext (D.image.subset (mem_range_self x)).1 rfl⟩

lemma open_image :
    range (D.openPoint h) = G.packet.Z G.s (univ \ J) := by
  rw [openPoint,ContinuousMap.coe_comp,range_comp,SFT.Hom.range_an,j,SFT.openImm_hom,
    Scheme.Opens.range_ι]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(D.image.subset (mem_range_self y)).1,mem_univ _,(D.mem_punctured h y).mp hy⟩
  · intro hx
    obtain ⟨y,rfl⟩ := D.image.symm.subset ⟨hx.1,hx.2.1⟩
    exact ⟨y,(D.mem_punctured h y).mpr hx.2.2,rfl⟩

lemma lift {z} (hz : z ∉ J) :
    ∃ i : D.T z ⟶ D.punct h, i ≫ D.j h = D.inc z := by
  have g : range (D.inc z).hom ⊆ range (D.j h).hom := by
    rw [j,SFT.openImm_hom, Scheme.Opens.range_ι]
    apply range_subset_iff.mpr
    refine rational_test ((D.inc z).hom ⁻¹ᵁ D.punctured h).isOpen fun x => ?_
    have e : G.f (D.point ((D.inc z).pt x)) = line G.s z :=
      mem_preimage.mp ((D.inc_image z).subset (mem_range_self x))
    exact (D.mem_punctured h ((D.inc z).pt x)).mpr (by rw [e]; exact hz)
  exact ⟨⟨IsOpenImmersion.lift _ _ g, by
      rw [← (D.j h).over,← Category.assoc, IsOpenImmersion.lift_fac,(D.inc z).over]⟩,
    SFT.Hom.ext (IsOpenImmersion.lift_fac ..)⟩

end Canvas
end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily
