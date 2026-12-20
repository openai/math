module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Families
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Pieces of the representing scheme

Translate our single chart. The translates already cover on the
locally finite type category; they remain a cover in general by
approximation. We also identify their overlaps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

variable {X : SchFT k} {T U V : Base k}

namespace Approx
open Spread

variable {A : Type} [CommRing A]
variable (k A) [Algebra k A]
abbrev src := (RingTower.fg k A).spec

def proj (i) : (src k A).obj i ⟶ Sp k :=
  WithTop.recTopCoe (Sp.map (algebraMap k A))
    (fun s => Sp.map (algebraMap k (Algebra.adjoin k (s : Set A)))) i

theorem natural : (src k A).Natural (.const _ (Sp k)) (proj k A) := by
  classical
  intro i j h
  change (src k A).map h ≫ proj k A i = proj k A j ≫ 𝟙 _
  rw [Category.comp_id]
  induction i using WithTop.recTopCoe with
  | top => obtain rfl : j = ⊤ := top_le_iff.mp h; erw [Tower.map_refl, Category.id_comp]
  | coe i => induction j using WithTop.recTopCoe <;> exact (Sp.map_comp ..).symm

end Approx

open Spread Approx

private theorem approximate_map {A : Type} [CommRing A] {a : Sp A ⟶ Sp k}
    {ι : Type} [Finite ι] (f : prod X (base a) ⟶ PSpace ι) :
    ∃ (T : Base k) (_ : LocallyOfFiniteType T.hom) (i : base a ⟶ T) (g : prod X T ⟶ PSpace ι),
      act X i ≫ g = f := by
  classical
  obtain ⟨φ,rfl⟩ : ∃ φ, Sp.map φ = a := ⟨_,Sp.map_pre _⟩
  let := φ.toAlgebra
  have hx := Tower.cartesian_const (I := WithTop (Finset A)) X.π
  let V := Tower.pb hx.natural (natural k A)
  have : V.Good := (hx.pb_snd (natural k A)).good_of_qcqs
    (fun i => inferInstance) (fun i => inferInstance)
  have := isFP_PSpace ι
  obtain ⟨j,hj,-,g,hg,-⟩ := (V.descends_map
    (WithTop.coe_ne_top (a := (∅ : Finset A))) (terminal.from (PSpace ι))
    (terminal.from _) f (Subsingleton.elim ..)).exists_stage
  obtain ⟨s,rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  let B := Algebra.adjoin k (s : Set A)
  have : Algebra.FiniteType k B := RingTower.finiteType_fg k A s
  let h : (↑s : WithTop (Finset A)) ≤ ⊤ := le_top
  let i : base (Sp.map φ) ⟶ base (proj k A s) :=
    Over.homMk _ ((natural k A h).trans (Category.comp_id _))
  refine ⟨_, ?_, i, g, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)
      (φ:=CommRingCat.ofHom (algebraMap k B))).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  · have e : act X i = V.map h := by
      apply pullback.hom_ext
      · rw [act_fst]; symm
        exact (Tower.natural_pb_fst hx.natural (natural k A) h).trans (Category.comp_id _)
      · rw [act_snd]; symm
        exact Tower.natural_pb_snd hx.natural (natural k A) h
    exact (congrArg (· ≫ g) e).trans hg

namespace Fam

/-- Approximation of line bundles via projective space. -/
theorem approx [IsProjective X.π] {A : Type} [CommRing A] {a : Sp A ⟶ Sp k}
    (x : Fam X (base a)) :
    ∃ (T : Base k) (_ : LocallyOfFiniteType T.hom) (i : base a ⟶ T) (y : Fam X T), pull i y = x := by
  obtain ⟨L,rfl⟩ := rep x
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple X.π
  have : IsAffineHom (base a).hom := by exact isAffineHom_of_isAffine a
  have : IsAffineHom (fst X (base a)) :=
    MorphismProperty.of_isPullback (P:=@IsAffineHom)
      (IsPullback.of_hasPullback X.π (base a).hom).flip this
  obtain ⟨n,ι,_,f,_,hf⟩ :=
    ((hH.pull_affine (fst X (base a))).eventually_isVeryAmple_mul L (snd X (base a))).exists
  obtain ⟨T,_,i,g,rfl⟩ := approximate_map f
  refine ⟨T, ‹_›, i, ofLine (g.lineMap (PSpace.O1 ι)) - ofLine ((fst X T).lineMap H ^ n), ?_⟩
  rw [map_sub,pull_ofLine,pull_ofLine,map_pow,← line_comp _ _ H,act_fst,
    ← line_comp,of_iso hf,mul,add_sub_cancel_left]

end Fam

namespace Base

/-- Pullback data over k, with underlying scheme literally the
pullback. -/
abbrev pb (f : T ⟶ V) (g : U ⟶ V) :=
  base (pullback.fst f.left g.left ≫ T.hom)

def fstBase (f : T ⟶ V) (g : U ⟶ V) : pb f g ⟶ T := Over.homMk _ (show pullback.fst _ _ ≫ _ = _ from rfl)
def sndBase (f : T ⟶ V) (g : U ⟶ V) : pb f g ⟶ U :=
  Over.homMk (pullback.snd _ _) (by
    change _ = pullback.fst _ _ ≫ T.hom
    rw [← Over.w g,← pullback.condition_assoc, Over.w f])

theorem sq (f : T ⟶ V) (g : U ⟶ V) :
    fstBase f g ≫ f = sndBase f g ≫ g := by
  ext : 1; exact pullback.condition

theorem lift {f : T ⟶ V} {g : U ⟶ V} {W : Base k} (a : W ⟶ T) (b : W ⟶ U)
    (e : a ≫ f = b ≫ g) :
    ∃ c, c ≫ fstBase f g = a ∧ c ≫ sndBase f g = b := by
  refine ⟨Over.homMk (pullback.lift a.left b.left (congrArg Over.Hom.left e)) ?_, ?_, ?_⟩
  · change _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc, Over.w]
  · ext : 1; exact pullback.lift_fst ..
  · ext : 1; exact pullback.lift_snd ..

end Base

open Base

namespace Cover
variable (C : Cover T)

def cover : T.left.OpenCover where
  I₀ := C.I
  X i := (C.obj i).left
  f i := (C.j i).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨C.covers,C.imm⟩

theorem hom_ext (f g : T ⟶ U) (e : ∀ i, C.j i ≫ f = C.j i ≫ g) : f = g := by
  ext : 1
  exact C.cover.hom_ext _ _ (fun i => congrArg Over.Hom.left (e i))

theorem glue_hom (f : ∀ i, C.obj i ⟶ U)
    (e : ∀ i j, fstBase (C.j i) (C.j j) ≫ f i = sndBase (C.j i) (C.j j) ≫ f j) :
    ∃ g, ∀ i, C.j i ≫ g = f i := by
  let g := C.cover.glueMorphisms (fun i => (f i).left)
    (fun i j => congrArg Over.Hom.left (e i j))
  have w (i) : (C.j i).left ≫ g = (f i).left := C.cover.ι_glueMorphisms _ _ _
  refine ⟨Over.homMk g (C.cover.hom_ext _ _ (fun i => ?_)), fun i => ?_⟩
  · change (C.j i).left ≫ _ = (C.j i).left ≫ _
    erw [← Category.assoc, w, Over.w, Over.w]
  · ext : 1; exact w i

end Cover

def cover (n : ∀ x, Nbd T x) : Cover T where
  I := T.left
  obj x := base (n x).p
  j x := (n x).j
  covers x := ⟨x,(n x).mem⟩

theorem hom_ext (f g : T ⟶ U) (h : ∀ x, ∃ n : Nbd T x, n.j ≫ f = n.j ≫ g) : f = g := by
  choose n e using h
  exact (cover n).hom_ext _ _ e

namespace Fam

def Monic (x : Fam X T) : Prop :=
  ∀ {U : Base k} (f g : U ⟶ T), pull f x = pull g x → f = g

/-- y lifts to the chart x. -/
def Fits (x : Fam X T) (y : Fam X U) : Prop :=
  ∃ f : U ⟶ T, pull f x = y

theorem Fits.pullback {x : Fam X T} {y : Fam X U} (h : Fits x y) (f : V ⟶ U) :
    Fits x (pull f y) :=
  let ⟨g,e⟩ := h; ⟨_, by rw [← e,← pull_comp]⟩

def Here (x : Fam X T) (y : Fam X U) (a : U.left) : Prop :=
  ∃ n : Nbd U a, Fits x (pull n.j y)

variable {x : Fam X T} {y : Fam X U} {a : U.left}

theorem here_of_open (f : V ⟶ U) [IsOpenImmersion f.left] (ha : a ∈ Set.range f.left)
    (h : Fits x (pull f y)) : Here x y a := by
  obtain ⟨n,hn⟩ := Nbd.small f.left.opensRange ha
  obtain ⟨g,hg⟩ := openLift f n.j hn
  exact ⟨n,by rw [← hg,pull_comp]; exact h.pullback _⟩

theorem of_here_pull (f : V ⟶ U) [IsOpenImmersion f.left] {b : V.left}
    (h : Here x (pull f y) b) : Here x y (f.left b) := by
  obtain ⟨n,hn⟩ := h
  have : IsOpenImmersion (n.j ≫ f).left := by rw [Over.comp_left]; infer_instance
  exact here_of_open (n.j ≫ f)
    (let ⟨_,e⟩ := n.mem; ⟨_,congrArg f.left e⟩)
    (by rw [pull_comp]; exact hn)

theorem here_pull (f : V ⟶ U) {b : V.left}
    (h : Here x y (f.left b)) : Here x (pull f y) b := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := Nbd.small (f.left ⁻¹ᵁ n.j.left.opensRange) (x:=b) n.mem
  obtain ⟨g,hg⟩ := openLift n.j (m.j ≫ f) (by
    rintro _ ⟨b,rfl⟩
    exact hm (Set.mem_range_self b))
  exact ⟨m,by rw [← pull_comp,← hg,pull_comp]; exact hn.pullback _⟩

def locus (x : Fam X T) (y : Fam X U) : U.left.Opens :=
  ⟨{a | Here x y a}, by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨n,hn⟩
    exact ⟨_,fun _ h => here_of_open n.j h hn,n.j.left.opensRange.isOpen,n.mem⟩⟩

theorem Monic.fit [IsProjective X.π] [IsIntegral (Fiber X)] (h : Monic x) (z : Point X)
    (e : ∀ a, Here x y a) : Fits x y := by
  choose n f hf using e
  obtain ⟨g,hg⟩ := (cover n).glue_hom f (fun (i j : U.left) => h _ _ (by
    change pull (fstBase (n i).j (n j).j ≫ f i) x =
      pull (sndBase (n i).j (n j).j ≫ f j) x
    rw [pull_comp,pull_comp,hf,hf,← pull_comp,← pull_comp,Base.sq]))
  exact ⟨g,(cover n).ext z fun i => by rw [← pull_comp,hg]; exact hf i⟩

/-- criterion tested on fields -/
def Around (x : Fam X T) : Prop :=
  ∀ {U : Base k} [LocallyOfFiniteType U.hom] (y : Fam X U)
    {K : Type} [Field K] {p : Sp K ⟶ Sp k} (t : base p ⟶ U),
    Fits x (pull t y) → Here x y (center t)

theorem Around.mem [LocallyOfFiniteType U.hom] (h : Around x)
    (f : V ⟶ U) (e : Fits x (pull f y)) :
    Set.range f.left ⊆ locus x y := by
  rintro _ ⟨b,rfl⟩
  let t : base (V.left.fromSpecResidueField b ≫ V.hom) ⟶ V :=
    Over.homMk _ (show V.left.fromSpecResidueField b ≫ _ = _ from rfl)
  have w : center t = b := Scheme.fromSpecResidueField_apply ..
  erw [← w, ← center_comp]
  exact h y (t ≫ f) (by erw [pull_comp]; exact e.pullback _)

end Fam

open Fam

/-- Chart as a piece of the functor. -/
structure Piece (X : SchFT k) where
  site : Base k
  [lft : LocallyOfFiniteType site.hom]
  fam : Fam X site
  monic : Monic fam
  around : Around fam

attribute [instance] Piece.lft

def Chart.piece {z : Point X} (C : Chart X z) : Piece X where
  site := C.baseObj
  fam := ofLine C.line
  monic := by
    intro U f g h
    refine hom_ext f g fun a => ?_
    obtain ⟨n⟩ : Nonempty (Nbd U a) := inferInstance
    refine ⟨n,C.mono _ _ (Fam.iso (C.norm.pull _) (C.norm.pull _) ?_)⟩
    rw [← pull_ofLine,← pull_ofLine,pull_comp,pull_comp,h]
  around := by
    intro U _ y K _ p t ht
    obtain ⟨N,hN,rfl⟩ := rep_norm y z
    obtain ⟨s,hs⟩ := ht
    have := LocallyOfFiniteType.isLocallyNoetherian U.hom
    obtain ⟨n,f,h⟩ := (C.around N hN t s (Fam.iso (hN.pull t) (C.norm.pull s) hs.symm)).exists
    exact ⟨n,f,of_iso h.symm⟩

namespace Piece

def const (T : Base k) (b : Fam X (star k)) := pull (toStar T) b

theorem pull_const (f : U ⟶ T) (b : Fam X (star k)) :
    pull f (const T b) = const U b := by
  rw [const,← pull_comp,toStar_uniq (f ≫ _)]
  rfl

def translate (C : Piece X) (b : Fam X (star k)) : Piece X where
  site := C.site
  fam := C.fam + const C.site b
  monic := by
    intro U f g h
    rw [map_add,map_add,pull_const,pull_const] at h
    exact C.monic f g (add_right_cancel h)
  around := by
    intro U _ y K _ p t ht
    obtain ⟨s,hs⟩ := ht
    have e : Fits C.fam (pull t (y - const U b)) :=
      ⟨s,by rw [map_sub,← hs,map_add,pull_const,pull_const,add_sub_cancel_right]⟩
    obtain ⟨n,f,h⟩ := C.around _ _ e
    exact ⟨n,f,by rw [map_add,h,map_sub,pull_const,pull_const,sub_add_cancel]⟩

end Piece

structure Atlas (X : SchFT k) where
  I : Type
  P : I → Piece X
  covers {T : Base k} (y : Fam X T) (a : T.left) : ∃ i, Here (P i).fam y a

namespace Piece

theorem translate_here [IsAlgClosed k] (C : Piece X) (t : star k ⟶ C.site)
    [LocallyOfFiniteType T.hom] (y : Fam X T) (a : T.left) :
    ∃ b, Here (C.translate b).fam y a := by
  obtain ⟨r,hr⟩ := rational (T:=T) isClosed_closure.isLocallyClosed
    ⟨a, subset_closure (Set.mem_singleton a)⟩
  let b := pull r y - pull t C.fam
  have fit : Fits (C.translate b).fam (pull r y) := by
    refine ⟨t, ?_⟩
    change pull t (C.fam + const _ b) = _
    rw [map_add,pull_const,const,← toStar_uniq (𝟙 (star k)), pull_id]
    exact add_sub_cancel _ _
  obtain ⟨_,h,rfl⟩ := mem_closure_iff.mp hr _ (locus _ _).isOpen
    ((C.translate b).around _ _ fit)
  exact ⟨b,h⟩

def atlas [IsAlgClosed k] [IsProjective X.π] (C : Piece X) (t : star k ⟶ C.site) :
    Atlas X where
  I := Fam X (star k)
  P := C.translate
  covers {T} y a := by
    obtain ⟨n⟩ : Nonempty (Nbd T a) := inferInstance
    obtain ⟨a',ha⟩ := n.mem
    obtain ⟨U,_,i,z,h⟩ := approx (pull n.j y)
    obtain ⟨b,hb⟩ := C.translate_here t z (i.left a')
    have := here_pull i hb
    rw [h] at this
    exact ⟨b,ha ▸ of_here_pull _ this⟩

end Piece

/-- Representation of overlap. -/
structure Overlap (C D : Piece X) where
  site : Base k
  p : site ⟶ C.site
  q : site ⟶ D.site
  [imm : IsOpenImmersion p.left]
  eqn : pull p C.fam = pull q D.fam
  lift {T : Base k} (f : T ⟶ C.site) (g : T ⟶ D.site) (h : pull f C.fam = pull g D.fam) :
    ∃ a, a ≫ p = f ∧ a ≫ q = g

attribute [instance] Overlap.imm

theorem overlap [IsProjective X.π] [IsIntegral (Fiber X)] (z : Point X) (C D : Piece X) :
    Nonempty (Overlap C D) := by
  let p := incl (locus D.fam C.fam)
  obtain ⟨q,e⟩ := Monic.fit D.monic z (fun a => here_pull p
    (show p.left a ∈ locus D.fam C.fam by exact a.property))
  refine ⟨{ site := _, p := p, q := q, eqn := e.symm, lift := ?_ }⟩
  intro T f g h
  have hf := Around.mem D.around f ⟨g,h.symm⟩
  obtain ⟨a,rfl⟩ := openLift p f (by simpa only [p,range_incl] using hf)
  exact ⟨_,rfl,D.monic _ _ (by rw [← h,pull_comp,pull_comp,e])⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
