module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Theory
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Double
import OAI.NumberTheory.Transcendence.Geo.Blowup.Dim
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.Coprod
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift

/-!
# Geometric setup for the trace

Package blowups and their properties, and construct disjoint sections
lifting any finite family of distinct points.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil

variable {S : Setting} {X A : SchFT S.O}

lemma proj_of_closed (i : A ⟶ X) [IsClosedImmersion i.hom] [IsProjective X.π] :
    IsProjective A.π := by
  rw [← i.over]
  exact IsProjective.comp_isClosedImmersion ..

private lemma existsPB {T : Scheme.{0}} {U V W : SFT T} (f : U ⟶ W) (g : V ⟶ W) :
    ∃ (Z : SFT T) (a : Z ⟶ U) (b : Z ⟶ V), IsPullback a.hom b.hom f.hom g.hom :=
  ⟨_,_,_, SFT.isPullback_hom (.of_hasPullback f g)⟩

/-- A blowup square of smooth projectives. -/
structure Bl (i : A ⟶ X) where
  B : SchFT S.O
  E : SchFT S.O
  p : B ⟶ X
  a : E ⟶ A
  j : E ⟶ B
  pb : IsPullback a.hom j.hom i.hom p.hom
  blow : i.hom.ker.IsBlowup p.hom
  smoothB : Smooth B.π
  projB : IsProjective B.π
  smoothE : Smooth E.π
  projE : IsProjective E.π

attribute [instance] Bl.smoothB Bl.projB Bl.smoothE Bl.projE

namespace Bl

open Scheme Scheme.IdealSheafData

-- Same argument as IsPullback.closed_ker from Deep.Frob.Scheme;
-- avoiding a large import here.
private lemma ker_pb {U V Z W : Scheme.{0}} {f : U ⟶ Z} {i : V ⟶ Z}
    {j : W ⟶ U} {g : W ⟶ V} (sq : IsPullback j g f i) [IsClosedImmersion i] :
    j.ker = i.ker.comap f := by
  rw [← sq.isoPullback_hom_fst]
  exact (Scheme.Hom.ker_comp_of_isIso ..).trans (ker_fst_of_isClosedImmersion i f)

private lemma properHom (i : A ⟶ X) [IsProjective A.π] : IsProper i.hom := by
  have : IsProper (i.hom ≫ X.π) := by rw [i.over]; exact IsProjective.isProper _
  exact IsProper.of_comp i.hom X.π

variable {i : A ⟶ X} (b : Bl i)

lemma comm : b.a ≫ i = b.j ≫ b.p := SFT.Hom.ext b.pb.w

variable [IsClosedImmersion i.hom]

lemma excision : IsProperExcision i.hom b.p.hom where
  closed := inferInstance
  proper := properHom b.p
  lifts := by
    intro K _ x hx
    have hne : i.hom.ker.eval x ≠ ⊥ := fun h => hx ((eval_ker_eq_bot_iff ..).mp h)
    apply b.blow.existsUnique_pt
    rw [(eq_bot_or_eq_top _).resolve_left hne]
    exact PrincipalCartier.top

instance : IsClosedImmersion b.j.hom :=
  MorphismProperty.of_isPullback b.pb inferInstance

lemma short [Smooth X.π] [IsProjective X.π] (T : Theory S) :
    Coh.ShortMV (T.pull i) (T.pull b.p) (T.pull b.a) (T.pull b.j) :=
  T.short b.pb b.excision

variable [Smooth X.π] [Smooth A.π]

private lemma si (i : A ⟶ X) [IsClosedImmersion i.hom] :
    X.π.SmoothIdeal i.hom.ker :=
  Hom.smoothIdeal_ker_iff.mpr ⟨by rw [i.over]; infer_instance, fun _ => X.π.smoothAt _⟩

lemma dimB {d : ℕ} (hd : Dim X d) : Dim b.B d := by
  intro y
  rw [← b.p.over, b.blow.rdim (si i) y (X.π.smoothAt _), hd]

lemma dimE {d : ℕ} (hd : Dim X d) : Dim b.E (d-1) := by
  intro y
  have h := b.blow.exceptional_rdim (si i) b.j.hom (ker_pb b.pb.flip) y
  rw [b.p.over,b.j.over,hd] at h
  omega

lemma red_blow : (red i).hom.ker.IsBlowup (red b.p).hom := by
  rw [ker_pb (red_comm i).pb.flip]
  exact b.blow.baseChangeSmooth (si i) (specCart X).pb (red_comm b.p).pb

variable [IsProjective X.π]

private lemma existsB (i : A ⟶ X) [IsClosedImmersion i.hom] :
    ∃ (B : SchFT S.O) (p : B ⟶ X), i.hom.ker.IsBlowup p.hom ∧ Smooth B.π ∧ IsProjective B.π := by
  obtain ⟨B,p,h⟩ := i.hom.ker.exists_isBlowup
  have hp := h.isProjective_comp (si i).fg X.π
  have := IsProjective.isProper (p ≫ X.π)
  have : IsSFT (p ≫ X.π) := {}
  exact ⟨⟨B,p ≫ X.π⟩, ⟨p,rfl⟩, h, h.smooth (si i), hp⟩

lemma nonempty (i : A ⟶ X) [IsClosedImmersion i.hom] : Nonempty (Bl i) := by
  obtain ⟨B,p,h,hb,hp⟩ := existsB i
  obtain ⟨E,a,j,pb⟩ := existsPB i p
  have : IsClosedImmersion j.hom := MorphismProperty.of_isPullback pb inferInstance
  have he := h.exceptional_smooth (si i) j.hom (ker_pb pb.flip)
  rw [p.over,j.over] at he
  exact ⟨⟨B,E,p,a,j,pb,h,hb,hp,he, proj_of_closed j⟩⟩

end Bl

/-! ## Partitions -/

section

open Scheme Scheme.IdealSheafData

variable {T : Scheme.{0}} {U V : SFT T} {ι : Type} {A : ι → SFT T}

lemma split_closed (f : U ⟶ V) (g : V ⟶ U) (e : f ≫ g = 𝟙 _) :
    IsClosedImmersion f.hom := by
  have : IsClosedImmersion (f.hom ≫ g.hom) := by
    change IsClosedImmersion (f ≫ g).hom
    rw [e]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact IsClosedImmersion.of_comp f.hom g.hom

lemma section_closed (f : SFT.base T ⟶ U) : IsClosedImmersion f.hom :=
  split_closed f U.toBase (Subsingleton.elim _ _)

lemma eval_eq_bot_iff_range (f : U ⟶ V) [IsClosedImmersion f.hom]
    {R : Type} [CommRing R] {s : T.pt R} (x : V.pt s) :
    f.hom.ker.eval x.val = ⊥ ↔ x ∈ Set.range f.pt := by
  rw [eval_ker_eq_bot_iff]
  constructor
  · rintro ⟨y, hy⟩
    have hy' : U.π.pt y = s := by rw [← f.over, pt.pt_comp, hy]; exact x.property
    exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩

lemma field_range (f : U ⟶ V) [IsClosedImmersion f.hom]
    {K : Type} [Field K] {s : T.pt K} (x : V.pt s) :
    x ∈ Set.range f.pt ↔ x.val.support ∈ Set.range f.hom := by
  rw [← eval_eq_bot_iff_range]
  have h := f.hom.support_ker.trans f.hom.isClosedEmbedding.isClosed_range.closure_eq
  rw [← h, SetLike.mem_coe, ← eval_ne_top_iff]
  exact ⟨fun he => he.symm ▸ bot_ne_top, fun he => (eq_bot_or_eq_top _).resolve_right he⟩

lemma pt_inj (f : U ⟶ V) [Mono f.hom]
    {R : Type} [CommRing R] {s : T.pt R} {x y : U.pt s} (h : f.pt x = f.pt y) : x = y :=
  Subtype.ext (f.hom.pt_injective (congrArg Subtype.val h))

def UniquePart (f : ∀ i, A i ⟶ U) : Prop :=
  ∀ x : U.X, ∃! i, x ∈ Set.range (f i).hom

lemma UniquePart.partition {f : ∀ i, A i ⟶ U} [∀ i, IsClosedImmersion (f i).hom]
    (h : UniquePart f) : Partition f := by
  intro K _ s
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ (e : (f i).pt x = (f j).pt y)
    obtain rfl := (h _).unique ((field_range (f i) _).mp ⟨x,e⟩)
      ((field_range (f j) _).mp ⟨y,rfl⟩)
    cases pt_inj _ e
    rfl
  · intro x
    obtain ⟨i,hi,-⟩ := h x.val.support
    obtain ⟨y,hy⟩ := (field_range _ x).mpr hi
    exact ⟨⟨i,y⟩,hy⟩

lemma UniquePart.base {B : ι → SFT T} {f : ∀ i, A i ⟶ U} {g : ∀ i, B i ⟶ V}
    {a : V ⟶ U} {b : ∀ i, B i ⟶ A i}
    (h : UniquePart f) (sq : ∀ i, IsPullback (b i).hom (g i).hom (f i).hom a.hom) :
    UniquePart g := by
  intro x
  have eq (i) : Set.range (g i).hom = a.hom ⁻¹' Set.range (f i).hom := by
    simpa using Scheme.image_preimage_eq_of_isPullback (sq i) Set.univ
  simp_rw [eq]
  exact h (a.hom x)

end

/-! ## Center lifting points -/

def closedPt (S : Setting) : Pts S.bot := SFT.basePt _

/-- A smooth center of disjoint sections lifting some finite family of points. -/
structure PointCenter {ι : Type} (v : ι → Pts X) where
  N : SchFT S.O
  n : N ⟶ X
  cl : IsClosedImmersion n.hom
  smooth : Smooth N.π
  dim : Dim N 0
  sec : ι → (S.bot ⟶ N)
  op (i) : IsOpenImmersion (sec i).hom
  union : UniquePart sec
  lift (i) : (sec i ≫ n).pt (closedPt S) = v i

attribute [instance] PointCenter.cl PointCenter.smooth PointCenter.op

namespace PointCenter

variable {ι : Type}

open Scheme IsLocalRing

lemma lift_single [Smooth X.π] (x : Pts X) : ∃ s : S.bot ⟶ X, s.pt (closedPt S) = x := by
  have := IsLocalHom.of_surjective S.σ S.surj
  have := IsAdicComplete.henselianRing S.O (maximalIdeal S.O)
  have : HenselianLocalRing S.O :=
    ⟨fun f hf x hx hu => HenselianRing.is_henselian f hf x hx (hu.map _)⟩
  let id : (Sp S.O).pt S.O := ⟨𝟙 _⟩
  have hx : X.π.pt x.val = id.map S.σ := by
    rw [x.property]
    exact pt.ext (Category.comp_id _).symm
  obtain ⟨y,hy,h⟩ := (X.π.smoothAt _).exists_lift_henselian S.surj hx
  exact ⟨⟨y.hom, congrArg pt.hom h⟩, Subtype.ext hy⟩

private lemma disjoint (f g : S.bot ⟶ X) {x y : S.bot.X}
    (h : f.hom x = g.hom y) :
    f.pt (closedPt S) = g.pt (closedPt S) := by
  have := IsLocalHom.of_surjective S.σ S.surj
  have := section_closed g
  have hx : x ⤳ (closedPt S).val.support :=
    show x ⤳ PrimeSpectrum.comap S.σ (closedPoint S.k) from by
      rw [comap_closedPoint]; exact specializes_closedPoint x
  have he := (hx.map f.hom.continuous).mem_closed g.hom.isClosedEmbedding.isClosed_range
    (show f.hom x ∈ Set.range g.hom from ⟨y,h.symm⟩)
  obtain ⟨z,hz⟩ := (field_range g (f.pt (closedPt S))).mpr he
  rw [← hz, Subsingleton.elim z (closedPt S)]

open Limits

lemma nonempty [Finite ι] [Smooth X.π] {v : ι → Pts X} (hinj : Function.Injective v) :
    Nonempty (PointCenter v) := by
  let F : ι → SchFT S.O := fun _ => S.bot
  have he (i) : Etale (F i).π := inferInstanceAs (Etale (𝟙 _))
  let : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have : Etale (∐ F).π := (SFT.sigma_local_iff (P := @Etale) F).mpr he
  have : IsProjective (∐ F).π := (SFT.isProjective_sigma F).mpr fun _ =>
    inferInstanceAs (IsProjective S.bot.π)
  choose f hf using (fun i => lift_single (v i))
  let n : (∐ F) ⟶ X := Sigma.desc f
  have hn : ∀ i, (Sigma.ι F i).hom ≫ n.hom = (f i).hom :=
    fun i => congrArg SFT.Hom.hom (Sigma.ι_comp_desc (f := F) f i)
  refine ⟨⟨_,n,?_,inferInstance, Hom.rdim_of_etale _, Sigma.ι F,
    fun _ => inferInstance, ?_, ?_⟩⟩
  · have hc i : IsClosedImmersion (f i).hom := section_closed _
    have : SurjectiveOnStalks n.hom := by
      apply (IsZariskiLocalAtSource.iff_of_openCover (P := @SurjectiveOnStalks)
        (SFT.sigmaCover F)).mpr
      intro i
      change SurjectiveOnStalks ((Sigma.ι F i).hom ≫ _)
      erw [hn (show ι from i)]
      infer_instance
    have := Bl.properHom n
    refine ⟨.of_continuous_injective_isClosedMap n.hom.continuous ?_ n.hom.isClosedMap⟩
    intro x y e
    obtain ⟨i,x,rfl⟩ := SFT.exists_sigmaι F x
    obtain ⟨j,y,rfl⟩ := SFT.exists_sigmaι F y
    rw [← Hom.comp_apply, ← Hom.comp_apply, hn, hn] at e
    have hv := disjoint (f i) (f j) e
    rw [hf,hf] at hv
    cases hinj hv
    rw [(f i).hom.isClosedEmbedding.injective e]
  · intro x
    obtain ⟨i,h⟩ := SFT.exists_sigmaι F x
    exact ⟨i,h,fun j hj => by_contra fun ne =>
      Set.disjoint_left.mp (SFT.disjoint_range_sigmaι F ne) hj h⟩
  · intro i
    rw [show Sigma.ι F i ≫ n = f i from SFT.Hom.ext (hn i)]
    exact hf i

variable {v : ι → Pts X} (N : PointCenter v) (b : Bl N.n)

instance [IsProjective X.π] : IsProjective N.N.π := proj_of_closed N.n

/-- Parts of the exceptional locus over a point center. -/
structure Parts where
  Y : ι → SchFT S.O
  k : ∀ i, Y i ⟶ b.E
  smooth (i) : Smooth (Y i).π
  proj (i) : IsProjective (Y i).π
  union : Partition k
  projects (i) (x : Pts (Y i)) : b.p.pt (b.j.pt ((k i).pt x)) = v i

attribute [instance] Parts.smooth Parts.proj

lemma parts_nonempty : Nonempty (Parts N b) := by
  choose Y t k sq using fun i => existsPB (N.sec i) b.a
  have hc (i) : IsClosedImmersion (k i).hom :=
    MorphismProperty.of_isPullback (sq i) (section_closed _)
  refine ⟨⟨Y,k,?_,fun i => proj_of_closed (k i), (N.union.base sq).partition, ?_⟩⟩
  · intro i
    have : IsOpenImmersion (k i).hom :=
      MorphismProperty.of_isPullback (sq i) inferInstance
    rw [← (k i).over]
    infer_instance
  · intro i x
    have he : k i ≫ b.a = t i ≫ N.sec i := SFT.Hom.ext (sq i).w.symm
    rw [← SFT.pt_comp, ← b.comm, SFT.pt_comp, ← SFT.pt_comp (k i), he,
      SFT.pt_comp, Subsingleton.elim ((t i).pt x) (closedPt S), ← SFT.pt_comp, N.lift]

end PointCenter

end OAI.NumberTheory.Transcendence.Deep.Weil
