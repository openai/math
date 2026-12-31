module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Dial.Ports.RotorPB
public import OAI.NumberTheory.Langlands.AG.QC.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Gallery

/-!
# Pic of drums over PID
Each rank-two projectivization with a section adds a ℤ summand
(`accord_bijective`), giving finite Pic generators and invariance
under extension of base among PIDs.

Surjectivity on a step P over X: use single affine-space cover Y→X
from AtlasProof. On Y the bundle is free, so by the two-chart calculation
any line on P, modulo O(1), becomes trivial above Y. Thus this residual line
is pulled back from base: the ratio cocycle of local trivializations indexed
by lifts to Y is constant along fibers (regular functions on a projective
line are constant, again by two charts). Hence equal to the ratio cocycle
along the section; this gives a global isomorphism with base pullback.

For injectivity: restrict one point, where no nonzero twist is trivial,
then restrict to the section.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]

open Space Module QC Line Dial

namespace Dial

open Langlands

variable {X Y : Space k} {A B : CommAlgCat.{0} k}

lemma frame_on {L : Line X} (D : DSpace X)
    (h : Pic.pull D.π L.cls = 0) : Nonempty (Framing D L) := by
  rw [Pic.pull_cls, cls_eq_zero_iff] at h
  obtain ⟨e⟩ := h
  let f : (Line.one D.space).sheaf ≅ (L.pull D.π).sheaf := e.symm
  exact ⟨{
    atPt := fun d => ⟨((Frame.one (X := D.space) ⟨_,d⟩).transport f).coeffL⟩
    naturality := by
      intro A B x y φ h d
      have hd : D.space.map φ ⟨x,d⟩ = ⟨y,D.map φ h d⟩ := by subst y; rfl
      have eq : ((Frame.one _).transport f).map φ hd = (Frame.one _).transport f := by
        erw [Frame.transport_map, Frame.one_map]
      exact congrArg (fun e => (⟨e.coeffL⟩ : L.Frame y)) eq
  }⟩

variable {M : QC X}

abbrev deck (M : QC X) (g : Y ⟶ X) := ProjB ((QC.pull g).obj M)
abbrev linkMap (M : QC X) (g : Y ⟶ X) := Grass.pullback g M 1

def Hatch (M : QC X) (g : Y ⟶ X) : DSpace (ProjB M) where
  obj {A} y := {d : Y A // g.app d = y.base}
  map φ h d := ⟨Y.map φ d.val, by rw [g.naturality, d.property, Grass.base_map_eq h]⟩
  map_id _ _ := Subtype.ext (Y.map_id _)
  map_map φ ψ _ _ _ := Subtype.ext (Y.map_comp φ ψ _).symm


variable {g : Y ⟶ X} {L : Line (ProjB M)}

lemma hatch_frame
    (h : Pic.pull (linkMap M g) L.cls = 0) : Nonempty (Framing (Hatch M g) L) := by
  apply frame_on
  let D := Hatch M g
  let snd : D.space ⟶ Y := {
    app := fun w => w.2.val
    naturality := fun _ _ => rfl
  }
  have e : D.π ≫ Grass.π M 1 = snd ≫ g := by ext A w; exact w.2.property.symm
  have sq := Grass.isPullback g M 1
  rw [← sq.lift_fst D.π snd e, Pic.pull_comp, h, map_zero]

lemma hatch_dense (hg : ZarSurj g) : (Hatch M g).LocallyNonempty := by
  intro A y
  refine (hg y.base).mono ?_
  rintro B φ ⟨d,h⟩
  exact ⟨⟨d,h⟩⟩

section

variable (F : Framing (Hatch M g) L)

include F in
def ratio (y : ProjB M A) (d e : Y A) (hd : g.app d = y.base) (he : g.app e = y.base) : A :=
  (F.atPt (x := y) ⟨d,hd⟩).ratio (F.atPt ⟨e,he⟩)

lemma ratio_map {y : ProjB M A} {z : ProjB M B} (φ : A ⟶ B)
    (h : (ProjB M).map φ y = z)
    {d e : Y A} {d' e' : Y B} (hd) (he) (hd') (he')
    (h1 : Y.map φ d = d') (h2 : Y.map φ e = e') :
    φ (ratio F y d e hd he) = ratio F z d' e' hd' he' := by
  subst d'; subst e'
  unfold ratio
  change (umap φ (_ : Aˣ)).val = _
  erw [← Rotor.ratio_umap φ h, F.naturality, F.naturality]
  rfl

lemma ratio_const (x : X A) (d e : Y A) (hd : g.app d = x) (he : g.app e = x)
    (b : Ports ((QC.pull (ofPoint x)).obj M)) :
    ∃ a, ∀ (y : ProjB M A) (h : x = y.base),
      ratio F y d e (hd.trans h) (he.trans h) = a := by
  let Z := deck M (ofPoint x)
  let inc := linkMap M (ofPoint x)
  have base {B} (z : Z B) (d : Y A) (hd : g.app d = x) :
      g.app (Y.map z.base d) = (inc.app z).base := by erw [g.naturality, hd]; rfl
  let t : (unit Z).Sec := {
    eval := fun z => ratio F (inc.app z) _ _ (base z d hd) (base z e he)
    naturality := by
      intro B C z w φ h
      subst w
      exact ratio_map F φ (inc.naturality φ z).symm _ _ _ _
        (Y.map_comp z.base φ _).symm (Y.map_comp z.base φ _).symm
  }
  obtain ⟨a,ha⟩ := b.rotor.constant t
  refine ⟨a, fun y h => ?_⟩
  obtain ⟨z,hz,hb⟩ := (Grass.isPullback (ofPoint x) M 1).exists_app y (𝟙 A)
    (h.symm.trans (X.map_id _).symm)
  subst y
  have hb' : (z.base : A ⟶ A) = 𝟙 _ := hb
  specialize ha A z
  change ratio F _ (Y.map z.base d) (Y.map z.base e) _ _ =
    (show A ⟶ A from z.base) a at ha
  have r : (show A ⟶ A from z.base) a = a :=
    congrArg (fun f : A ⟶ A => f a) hb'
  rw [r] at ha
  convert ha using 2 <;> rw [hb', Y.map_id]


variable (s : X ⟶ ProjB M) (hs : s ≫ Grass.π M 1 = 𝟙 _)

include hs

lemma section_base (x : X A) : (s.app x).base = x :=
  congrArg (fun f => Space.Hom.app f x) hs

def reset : Framing (Hatch M g) (L.pull (Grass.π M 1 ≫ s)) where
  atPt {A y} d := Frame.pull _ (F.atPt (x := s.app y.base)
    ⟨d.val, d.property.trans (section_base s hs _).symm⟩)
  naturality := by
    intro A B y z φ h d
    have h' : (ProjB M).map φ (s.app y.base) = s.app z.base := by
      rw [← s.naturality, Grass.base_map_eq h]
    exact congrArg (Frame.pull (Grass.π M 1 ≫ s))
      (F.naturality φ h' ⟨d.val, d.property.trans (section_base s hs _).symm⟩)

end

def roomBase (M : QC X) (x : X A) (b : Basis Bool A (M.obj x)) :
    Ports ((QC.pull (ofPoint x)).obj M) :=
  (M.isBC (𝟙 A) rfl).basis b

lemma hatch_return (s : X ⟶ ProjB M) (hs : s ≫ Grass.π M 1 = 𝟙 _)
    (hg : ZarSurj g)
    (hb : ∀ {A : CommAlgCat.{0} k} (d : Y A), Nonempty (Basis Bool A (M.obj (g.app d))))
    (z : Pic (ProjB M))
    (hz : Pic.pull (linkMap M g) z = 0) :
    z = Pic.pull (Grass.π M 1) (Pic.pull s z) := by

  induction z with | cls L =>
  obtain ⟨F⟩ := hatch_frame hz
  rw [← Pic.pull_comp, Pic.pull_cls]
  apply cls_eq
  refine F.iso (reset F s hs) (hatch_dense hg) ?_
  rintro A y ⟨d,hd⟩ ⟨e,he⟩
  obtain ⟨b⟩ : Nonempty (Basis Bool A (M.obj y.base)) := hd ▸ hb d
  obtain ⟨a,ha⟩ := ratio_const F y.base d e hd he (roomBase _ _ b)
  exact Units.ext ((ha y rfl).trans (ha (s.app y.base) (section_base s hs _).symm).symm)

lemma grid_returns (s : X ⟶ ProjB M) (hs : s ≫ Grass.π M 1 = 𝟙 _)
    (x : X A) (hx : ZarSurj (ofPoint x))
    (b : Basis Bool A (M.obj x))
    [IsDomain A] [UniqueFactorizationMonoid A]
    (z : Pic (ProjB M)) :
    ∃ (d : ℤ) (y : Pic X),
      z = Pic.pull (Grass.π M 1) y + d • (ProjB.O1 M).cls := by
  let c := roomBase M x b
  obtain ⟨d,hd⟩ := c.rotor.generated _ c.post_charge (Pic.pull (linkMap M (ofPoint x)) z)
  let t := z - d • (ProjB.O1 M).cls
  refine ⟨d, Pic.pull s t, sub_eq_iff_eq_add.mp ?_⟩
  apply hatch_return s hs hx (fun f => ⟨(M.isBC f rfl).basis b⟩)
  rw [map_sub, hd, map_zsmul]
  exact sub_self _


lemma spec_zero [IsDomain A] [UniqueFactorizationMonoid A]
    (x : Pic (Spec A)) : x = 0 := by
  induction x with | cls L =>
  obtain ⟨e⟩ := gcdFrame L (𝟙 A) (fun _ => ⟨inferInstance, inferInstance⟩)
  exact (cls_eq_zero_iff L).mpr ⟨(specEv A).preimageIso e.coeffL.toModuleIso⟩

lemma zero_weight [IsDomain A] [UniqueFactorizationMonoid A]
    (x : X A) (b : Basis Bool A (M.obj x)) (d : ℤ) (y : Pic X)
    (h : Pic.pull (Grass.π M 1) y + d • (ProjB.O1 M).cls = 0) : d = 0 := by
  let c := roomBase M x b
  have h' := congrArg (Pic.pull (Grass.pullback (ofPoint x) M 1)) h
  rw [map_zero, map_add, map_zsmul, ← Pic.pull_comp, Grass.pullback_π,
    Pic.pull_comp, spec_zero (Pic.pull (ofPoint x) y), map_zero, zero_add] at h'
  exact c.rotor.no_twist _ c.post_charge d h'

lemma pic_iso_inj (e : X ≅ Y) : Function.Injective (Pic.pull e.hom) := by
  intro x z h
  have q := congrArg (Pic.pull e.inv) h
  simpa [← Pic.pull_comp, Pic.pull_id] using q

lemma pt_zero [IsDomain k] [UniqueFactorizationMonoid k]
    (x : Pic (pt k)) : x = 0 := by
  apply pic_iso_inj (ptIso k).symm
  rw [map_zero]
  exact spec_zero _

variable [IsDomain k] [IsPrincipalIdealRing k]

lemma drum_step {d} (h : Drum X d) (rk : M.HasRank 2)
    (s : X ⟶ ProjB M) (hs : s ≫ Grass.π M 1 = 𝟙 _)
    (z : Pic (ProjB M)) :
    ∃ (d : ℤ) (y : Pic X),
      z = Pic.pull (Grass.π M 1) y + d • (ProjB.O1 M).cls := by
  obtain ⟨I, _, x, hx⟩ := h.palace.gridded
  obtain ⟨b⟩ : Nonempty (Basis Bool (Grid k I) (M.obj x)) :=
    grid_unrestricted I (by simpa using rk x)
  apply grid_returns s hs x _ b
  intro A y
  refine (hx A y).mono ?_
  rintro B φ ⟨t,h⟩
  exact ⟨mark t,h⟩

end Dial

variable {X : Space k} {d : ℕ}

lemma Drum.has_site (h : Drum X d) : Nonempty (Space.pt k ⟶ X) := by
  induction h with
  | pt => exact ⟨𝟙 _⟩
  | step _ _ s _ _ ih => exact ⟨ih.some ≫ s⟩
  | iso e _ ih => exact ⟨ih.some ≫ e.inv⟩

lemma pic_iso {Y : Space k} (e : X ≅ Y) : Function.Bijective (Pic.pull e.hom) :=
  ⟨pic_iso_inj e, fun x => ⟨Pic.pull e.inv x, by rw [← Pic.pull_comp, e.hom_inv_id, Pic.pull_id]⟩⟩

def accord (M : QC X) : Pic X × ℤ →+ Pic (ProjB M) where
  toFun p := Pic.pull (Grass.π M 1) p.1 + p.2 • (ProjB.O1 M).cls
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel

variable {M : QC X} {l : Type} [CommRing l] (σ : k →+* l)

lemma new_sec (s : X ⟶ ProjB M) (hs : s ≫ Grass.π M 1 = 𝟙 _) :
    ∃ s, s ≫ Grass.π ((QC.baseChange σ).obj M) 1 = 𝟙 _ := by
  refine ⟨s.baseChange σ ≫ (grassBC σ M 1).hom, ?_⟩
  exact congrArg (baseChangeFunctor σ).map hs

lemma Drum.bc (h : Drum X d) : Drum (X.baseChange σ) d := by
  induction h with
  | pt => exact .pt
  | iso e _ ih => exact .iso ((baseChangeFunctor σ).mapIso e) ih
  | step M rk s hs _ ih =>
    obtain ⟨t,ht⟩ := new_sec σ s hs
    exact .iso (grassBC σ M 1) (.step _ (fun A x => @rk (restrictAlg σ A) x) t ht ih)

variable [IsDomain k] [IsPrincipalIdealRing k]


lemma Drum.accord_bijective (h : Drum X d) (rk : M.HasRank 2)
    (s : X ⟶ ProjB M) (hs : s ≫ Grass.π M 1 = 𝟙 _) :
    Function.Bijective (accord M) := by
  constructor
  · obtain ⟨I, _, x, _⟩ := h.palace.gridded
    obtain ⟨b⟩ : Nonempty (Basis Bool (Grid k I) (M.obj x)) :=
      grid_unrestricted I (by simpa using rk x)
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨y,d⟩ e
    obtain rfl := zero_weight x b d y e
    change Pic.pull _ y + (0 : ℤ) • _ = 0 at e
    rw [zero_smul, add_zero] at e
    have q := congrArg (Pic.pull s) e
    rw [← Pic.pull_comp, hs, Pic.pull_id, map_zero] at q
    exact q ▸ rfl
  · intro z
    obtain ⟨m,y,t⟩ := drum_step h rk s hs z
    exact ⟨(y,m), t.symm⟩

lemma Drum.pic_change [IsDomain l] [IsPrincipalIdealRing l]
    (h : Drum X d) :
    Function.Bijective (Pic.baseChange (X := X) σ) := by
  induction h with
  | pt =>
    exact ⟨fun {x y} _ => (pt_zero x).trans (pt_zero y).symm, fun x =>
      ⟨0, by rw [map_zero]; exact (pt_zero x).symm⟩⟩
  | iso e _ ih =>
    apply ((pic_iso e).of_comp_iff _).mp
    convert! (pic_iso ((baseChangeFunctor σ).mapIso e)).comp ih using 1
    exact funext (Pic.baseChange_pull σ e.hom)
  | step M rk s hs h ih =>
    obtain ⟨t,ht⟩ := new_sec σ s hs
    have f := (h.bc σ).accord_bijective (M := (QC.baseChange σ).obj M)
      (fun A x => @rk (restrictAlg σ A) x) t ht
    apply ((h.accord_bijective rk s hs).of_comp_iff _).mp
    convert (pic_iso (grassBC σ M 1)).comp (f.comp (ih.prodMap (Function.bijective_id (α := ℤ))))
      using 1
    funext p
    change Pic.baseChange σ (Pic.pull _ p.1 + p.2 • _) =
      Pic.pull _ (Pic.pull _ (Pic.baseChange σ p.1) + p.2 • _)
    rw [map_add, map_zsmul, Pic.baseChange_pull, Pic.baseChange_cls,
        map_add, map_zsmul, ← Pic.pull_comp, Pic.pull_cls]
    rfl

lemma Drum.supply (h : Drum X d) :
    ∃ L : Fin d → QC.Line X, ∀ x, PicGenerated L x := by
  induction h with
  | pt =>
    refine ⟨Fin.elim0, fun x => ?_⟩
    rw [pt_zero x]
    exact .zero
  | iso e _ ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨fun i => (L i).pull e.hom, fun x => ?_⟩
    obtain ⟨y,rfl⟩ := (pic_iso e).2 x
    exact PicGenerated.maps (L := L) (Pic.pull e.hom) (fun i => PicGenerated.line i) (hL y)
  | @step X d M rk s hs h ih =>
    obtain ⟨L,hL⟩ := ih
    let p := Grass.π M 1
    let L' : Fin (d+1) → QC.Line (ProjB M) :=
      Fin.cons (ProjB.O1 M) (fun i => (L i).pull p)
    refine ⟨L', fun x => ?_⟩
    obtain ⟨n,y,rfl⟩ := drum_step h rk s hs x
    refine .add (PicGenerated.maps (L := L) (Pic.pull p) ?_ (hL y))
      ((PicGenerated.line (L := L') 0).zsmul n)
    intro i
    simpa [L'] using PicGenerated.line (L := L') i.succ

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
