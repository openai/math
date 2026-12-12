module

public import OAI.NumberTheory.Transcendence.Deep.Weil.FrobForm
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Coordinate Frobenius

Two kinds of special endomorphisms:
* `Coordinate`: q-power in some projective coordinates (special fiber).
* `Framed`: q-power in liftable projective coordinates.

The first can be obtained from `FrobForm`.
The second is closed under products, and in the cohomological
application gives the hyperplane action and palindromy.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

namespace OAI.NumberTheory.Transcendence.Deep.Weil

variable {ι κ : Type}

/-- Jointly monic with structure map. -/
def Embeds {T : Scheme.{0}} (A : SFT T) (a : A.X ⟶ PSpace ι) : Prop :=
  ∀ {Z : Scheme.{0}} {x y : Z ⟶ A.X},
    x ≫ A.π = y ≫ A.π → x ≫ a = y ≫ a → x = y

section

variable {T : Scheme.{0}} {A B : SFT T} {a : A.X ⟶ PSpace ι}

lemma Embeds.pre (ha : Embeds A a) (f : B ⟶ A) [Mono f.hom] :
    Embeds B (f.hom ≫ a) := by
  intro Z x y h₁ h₂
  rw [← cancel_mono f.hom]
  exact ha (by rw [Category.assoc, Category.assoc, f.over, h₁])
    (by rw [Category.assoc, Category.assoc, h₂])

lemma Embeds.cart {U : Scheme.{0}} {A' : SFT U} {u : U ⟶ T}
    (ha : Embeds A a) (c : SFT.Cart u A' A) :
    Embeds A' (c.hom ≫ a) := by
  intro Z x y h₁ h₂
  refine c.pb.hom_ext (ha ?_ (by rw [Category.assoc, Category.assoc,h₂])) h₁
  rw [Category.assoc,Category.assoc,c.pb.w, ← Category.assoc,h₁, Category.assoc]

lemma Embeds.ext (ha : Embeds A a) {f g : B ⟶ A}
    (h : f.hom ≫ a = g.hom ≫ a) : f = g :=
  SFT.Hom.ext (ha (f.over.trans g.over.symm) h)

lemma Embeds.points (ha : Embeds A a)
    {R : Type} [CommRing R] {s : T.pt R} {x y : A.pt s}
    (h : a.pt x.val = a.pt y.val) : x = y :=
  Subtype.ext (Scheme.pt.ext (ha
    (congrArg Scheme.pt.hom (x.property.trans y.property.symm))
    (congrArg Scheme.pt.hom h)))

lemma Embeds.closed [Finite ι] [IsProjective A.π]
    (ha : Embeds A a) : IsClosedImmersion (PSpace.relLift A a).hom := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · rw [← IsProper.comp_iff (g := (PSpace.rel ι T).π), SFT.Hom.over]
    exact IsProjective.isProper _
  · constructor
    intro Z x y h
    apply ha
    · rw [← (PSpace.relLift A a).over, ← Category.assoc,h,Category.assoc]
    · rw [← PSpace.relLift_snd A a, ← Category.assoc,h,Category.assoc]

lemma embeds_space [Finite ι] :
    Embeds (PSpace.rel ι T) (PSpace.relSnd ι T) :=
  fun h => (PSpace.rel_pb ι T).hom_ext h

lemma exists_embeds (A : SFT T) [IsProjective A.π] :
    ∃ (ι : Type) (_ : Finite ι) (a : A.X ⟶ PSpace ι), Embeds A a := by
  obtain ⟨ι,_,a,_⟩ := (PSpace.isProjective_iff_rel A).mp inferInstance
  exact ⟨ι, inferInstance, _, embeds_space.pre a⟩

end

section

variable {A Z : Scheme.{0}}

def combine (a : A ⟶ PSpace ι) (b : A ⟶ PSpace κ) : A ⟶ PSpace (ι × κ) :=
  prod.lift a b ≫ PSpace.segre ι κ

lemma combine_comp (a : A ⟶ PSpace ι) (b : A ⟶ PSpace κ) (x : Z ⟶ A) :
    x ≫ combine a b = combine (x ≫ a) (x ≫ b) := by
  rw [combine,combine, ← Category.assoc, prod.comp_lift]

lemma combine_eq {a : A ⟶ PSpace ι} {b : A ⟶ PSpace κ} {x y : Z ⟶ A} :
    x ≫ combine a b = y ≫ combine a b ↔
      x ≫ a = y ≫ a ∧ x ≫ b = y ≫ b := by
  rw [combine_comp,combine_comp]
  constructor
  · have := PSpace.segre_mono ι κ
    rw [combine,combine,cancel_mono]
    intro h
    constructor
    · rw [← prod.lift_fst (x ≫ a) (x ≫ b), h, prod.lift_fst]
    · rw [← prod.lift_snd (x ≫ a) (x ≫ b), h, prod.lift_snd]
  · rintro ⟨h,h'⟩; rw [h,h']

end

lemma Embeds.combine_left {T : Scheme.{0}} {A : SFT T} {a : A.X ⟶ PSpace ι}
    (ha : Embeds A a) (b : A.X ⟶ PSpace κ) :
    Embeds A (combine a b) :=
  fun h₁ h₂ => ha h₁ (combine_eq.mp h₂).1

lemma Embeds.prod {T : Scheme.{0}} {A B : SFT T}
    {a : A.X ⟶ PSpace ι} {b : B.X ⟶ PSpace κ} (ha : Embeds A a) (hb : Embeds B b) :
    Embeds (A.prod B) (combine ((A.fst B).hom ≫ a) ((A.snd B).hom ≫ b)) := by
  intro Z x y h₁ h₂
  obtain ⟨hl,hr⟩ := combine_eq.mp h₂
  refine (A.prod_pb B).hom_ext (ha ?_ ?_) (hb ?_ ?_)
  · rw [Category.assoc,Category.assoc,SFT.Hom.over,h₁]
  · rw [Category.assoc,Category.assoc,hl]
  · rw [Category.assoc,Category.assoc,SFT.Hom.over,h₁]
  · rw [Category.assoc,Category.assoc,hr]

/-! ## Compatibility with coordinates -/

variable {S : Setting} {X Y : SchFT S.O} {n : ℕ}

instance [IsProjective X.π] : IsProjective (special X).π :=
  MorphismProperty.of_isPullback (specCart X).pb inferInstance

def proj (X : SchFT S.O) {A : Scheme.{0}} (a : X.X ⟶ A) :=
  (specCart X).hom ≫ a

lemma proj_comp (g : X ⟶ Y) {A : Scheme.{0}} (a : Y.X ⟶ A) :
    proj X (g.hom ≫ a) = (red g).hom ≫ proj Y a :=
  ((red_comm g).eq_assoc a).symm

/-- Absolute Frobenius on special fiber. -/
def absF (X : SchFT S.O) (n : ℕ) :=
  (special X).X.iterateFrobenius S.p
    ((special X).natCast_zero S.p (CharP.cast_eq_zero _ _)) n

@[reassoc]
lemma absF_nat (g : (special X).X ⟶ (special Y).X) (n : ℕ) :
    g ≫ absF Y n = absF X n ≫ g :=
  Scheme.iterateFrobenius_naturality ..

/-- Coordinate compatibility. -/
def Coord (n : ℕ) (f : SpecEnd X) (a : (special X).X ⟶ PSpace ι) : Prop :=
  f.hom ≫ a = absF X n ≫ a

variable {f : SpecEnd X} {g : SpecEnd Y} {a : (special X).X ⟶ PSpace ι}

lemma coord_combine (b : (special X).X ⟶ PSpace κ) :
    Coord n f (combine a b) ↔ Coord n f a ∧ Coord n f b :=
  combine_eq

lemma Coord.comm (h : Coord n f a) (ha : Embeds (special X) a)
    (u : special Y ⟶ special X) (k : Coord n g (u.hom ≫ a)) :
    g ≫ u = u ≫ f := by
  refine ha.ext ?_
  rw [SFT.comp_hom, SFT.comp_hom, Category.assoc, Category.assoc,
    h, k, absF_nat_assoc]

lemma Coord.unique (h : Coord n f a) (ha : Embeds (special X) a)
    {f' : SpecEnd X} (h' : Coord n f' a) : f = f' :=
  ha.ext (h.trans h'.symm)

lemma Coord.pre (h : Coord n f a)
    (u : special Y ⟶ special X) (e : g ≫ u = u ≫ f) :
    Coord n g (u.hom ≫ a) := by
  rw [Coord, ← Category.assoc, ← SFT.comp_hom, e, SFT.comp_hom, Category.assoc, h, absF_nat_assoc]

lemma Coord.pow (h : Coord n f a) (m : ℕ) : Coord (n*m) (f^m) a := by
  induction m with
  | zero =>
    rw [Coord,pow_zero,mul_zero,absF,Scheme.iterateFrobenius_zero,
      CategoryTheory.End.one_def,SFT.id_hom]
  | succ m ih =>
    have he : absF X (n*(m+1)) = absF X (n*m) ≫ absF X n :=
      by rw [Nat.mul_succ, absF, Scheme.iterateFrobenius_add]; rfl
    rw [Coord,pow_succ,CategoryTheory.End.mul_def,SFT.comp_hom,
      Category.assoc, ih, absF_nat_assoc, h, he, Category.assoc]

def coordPt (X : SchFT S.O) (a : (special X).X ⟶ PSpace ι) (x : Pts X) :=
  a.pt ((specPts X).symm x).val

lemma Embeds.inj (ha : Embeds (special X) a) : Function.Injective (coordPt X a) :=
  fun _ _ h => (specPts X).symm.injective (ha.points h)

lemma Coord.action (h : Coord n f a) (x : Pts X) :
    coordPt X a (act f x) = (coordPt X a x).map (iterateFrobenius S.k S.p n) := by
  rw [coordPt,up_act,SFT.pt_val, ← Scheme.pt.pt_comp,h, Scheme.pt.pt_comp, absF,
    Scheme.iterateFrobenius_pt, Scheme.pt.pt_map]
  rfl

lemma Setting.one_lt (S : Setting) (hn : 0 < n) : 1 < S.p^n :=
  one_lt_pow₀ S.prime.out.one_lt hn.ne'

lemma Coord.jet (h : Coord n f a) (ha : Embeds (special X) a)
    (hn : 0 < n) : FlatJet f := by
  intro R R' _ _ _ u hu s x y hxy
  have := CharP.of_ringHom_of_ne_zero s.toRingHom S.p S.prime.out.ne_zero
  have he : (a.pt x.val).map u = (a.pt y.val).map u := by
    rw [← Scheme.pt.pt_map, ← Scheme.pt.pt_map]
    exact congrArg a.pt (congrArg Subtype.val hxy)
  apply ha.points
  rw [SFT.pt_val,SFT.pt_val, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp,
    h, Scheme.pt.pt_comp, Scheme.pt.pt_comp, absF, Scheme.iterateFrobenius_pt,
    Scheme.iterateFrobenius_pt, Scheme.pt.pt_map, Scheme.pt.pt_map]
  obtain ⟨v,hv⟩ := PSpace.exists_rep (a.pt x.val)
  obtain ⟨w,hw⟩ := PSpace.exists_rep (a.pt y.val)
  rw [(hv.map _).eq_iff_cross (hw.map _)] at he ⊢
  intro i j
  simp only [Function.comp_apply]
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, iterateFrobenius_def]
  have hm : v i * w j - v j * w i ∈ RingHom.ker u := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul,sub_eq_zero]
    exact he i j
  exact ((Ideal.pow_le_pow_right (S.one_lt hn)).trans hu.le) (Ideal.pow_mem_pow hm _)

def Coordinate (n : ℕ) (f : SpecEnd X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a : (special X).X ⟶ PSpace ι),
    Embeds (special X) a ∧ Coord n f a

def Framed (n : ℕ) (f : SpecEnd X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a : X.X ⟶ PSpace ι),
    Embeds X a ∧ Coord n f (proj X a)

lemma Coordinate.pow (h : Coordinate n f) (m : ℕ) : Coordinate (n*m) (f^m) :=
  let ⟨ι,fin,a,ha,hf⟩ := h
  ⟨ι,fin,a,ha,hf.pow m⟩

lemma Coordinate.pre (h : Coordinate n f)
    (u : special Y ⟶ special X) [Mono u.hom] (e : g ≫ u = u ≫ f) :
    Coordinate n g :=
  let ⟨ι,fin,_,ha,hf⟩ := h
  ⟨ι,fin,_,ha.pre u,hf.pre u e⟩

lemma FrobForm.coordinate (h : FrobForm f n) : Coordinate n f := by
  obtain ⟨B,u,A,_,_,c,hp,h⟩ := h
  obtain ⟨ι,fin,a,ha⟩ := exists_embeds A
  refine ⟨ι,fin,_,ha.cart c, ?_⟩
  rw [Coord, ← Category.assoc,h,absF,
    Scheme.iterateFrobenius_naturality,Category.assoc]

lemma Embeds.proj' {u : X.X ⟶ PSpace ι} (hu : Embeds X u) :
    Embeds (special X) (proj X u) := hu.cart (specCart X)

lemma Framed.coordinate (h : Framed n f) : Coordinate n f :=
  let ⟨ι,fin,_,ha,hf⟩ := h
  ⟨ι,fin,_,ha.proj',hf⟩

lemma Framed.prod (hf : Framed n f) (hg : Framed n g) :
    Framed n (specProd f g) := by
  obtain ⟨ι,_,a,ha,hf⟩ := hf
  obtain ⟨κ,_,b,hb,hg⟩ := hg
  refine ⟨ι × κ,inferInstance,_,ha.prod hb,?_⟩
  rw [proj, combine_comp, ← proj, ← proj, proj_comp,proj_comp, coord_combine]
  exact ⟨hf.pre _ (prod_fst f g), hg.pre _ (prod_snd f g)⟩

/-! ## Projective space -/

variable [Finite ι]

def spaceCoord (S : Setting) (ι : Type) [Finite ι] :=
  proj (S.space ι) (PSpace.relSnd ι _)

lemma space_embeds : Embeds (special (S.space ι)) (spaceCoord S ι) :=
  embeds_space.proj'

private lemma universal_space {Z : Scheme.{0}} (f : Z ⟶ Sp S.k) (a : Z ⟶ PSpace ι) :
    ∃ g, g ≫ (special (S.space ι)).π = f ∧ g ≫ spaceCoord S ι = a := by
  have pb := (specCart (S.space ι)).pb
  let x : Z ⟶ (S.space ι).X := prod.lift (f ≫ Sp.map S.σ) a
  refine ⟨pb.lift x f (prod.lift_fst ..), pb.lift_snd .., ?_⟩
  rw [spaceCoord, proj, ← Category.assoc]
  erw [pb.lift_fst]
  exact prod.lift_snd ..

lemma space_exists (n : ℕ) :
    ∃ f, Coord n f (spaceCoord S ι) := by
  obtain ⟨g,h,e⟩ := universal_space (special (S.space ι)).π
    (absF _ n ≫ spaceCoord S ι)
  exact ⟨CategoryTheory.End.of ⟨g,h⟩, e⟩

def PEnd (S : Setting) (ι : Type) [Finite ι] (n : ℕ) : SpecEnd (S.space ι) :=
  (space_exists n).choose

lemma coordP : Coord n (PEnd S ι n) (spaceCoord S ι) :=
  (space_exists n).choose_spec

lemma framedP : Framed n (PEnd S ι n) :=
  ⟨ι,inferInstance,_,embeds_space,coordP⟩

lemma powP (m : ℕ) : PEnd S ι n ^ m = PEnd S ι (n*m) :=
  (coordP.pow m).unique space_embeds coordP

lemma pt_space (x : Pts (S.space ι)) :
    coordPt _ (spaceCoord S ι) x = PSpace.relPt x := by
  obtain ⟨x,rfl⟩ := (specPts _).surjective x
  rw [spaceCoord,coordPt,Equiv.symm_apply_apply,proj,Scheme.pt.pt_comp]
  rfl

lemma actP (x : Pts (S.space ι)) :
    PSpace.relPt (act (PEnd S ι n) x) = (PSpace.relPt x).map (iterateFrobenius S.k S.p n) := by
  rw [← pt_space, ← pt_space]
  exact coordP.action x

lemma Framed.comm (h : Framed n f) [IsProjective X.π] :
    ∃ (κ : Type) (_ : Finite κ) (a : X ⟶ S.space κ) (_ : IsClosedImmersion a.hom),
      f ≫ red a = red a ≫ PEnd S κ n := by
  obtain ⟨κ,fin,a,ha,h⟩ := h
  refine ⟨κ,fin,_,ha.closed,coordP.comm space_embeds _ ?_⟩
  rwa [spaceCoord, ← proj_comp, PSpace.relLift_snd]

private lemma through_abs [Finite κ] (T : Scheme.{0}) (e : ι ↪ κ) :
    ∃ h, (PSpace.relEmb T e).hom ≫ PSpace.relSnd κ T = PSpace.relSnd ι T ≫ h := by
  let u := terminal.from T
  rw [← PSpace.relCart_snd κ u, (PSpace.relCart_comm_relEmb u e).eq_assoc]
  let t : PSpace ι ⟶ (PSpace.rel ι (⊤_ _)).X :=
    prod.lift (terminal.from _) (𝟙 _)
  have fac : (PSpace.relCart ι u).hom = PSpace.relSnd ι T ≫ t := by
    apply (PSpace.rel_pb ..).hom_ext (Subsingleton.elim _ _)
    rw [PSpace.relCart_snd, Category.assoc,
      show t ≫ PSpace.relSnd _ _ = 𝟙 _ from prod.lift_snd .., Category.comp_id]
  rw [fac, Category.assoc]
  exact ⟨_,rfl⟩

lemma exists_line (S : Setting) (n : ℕ) (hi : 2 ≤ Nat.card ι) :
    ∃ (j : S.space (Fin 2) ⟶ S.space ι) (_ : IsClosedImmersion j.hom),
      PEnd S (Fin 2) n ≫ red j = red j ≫ PEnd S ι n := by
  let e := (Fin.castLEEmb hi).trans (Finite.equivFin ι).symm.toEmbedding
  refine ⟨_,PSpace.isClosedImmersion_relEmb _ e,coordP.comm space_embeds _ ?_⟩
  obtain ⟨h,he⟩ := through_abs (Sp S.O) e
  rw [spaceCoord, ← proj_comp, he, proj, ← Category.assoc, ← proj, ← spaceCoord, Coord,
    ← Category.assoc, coordP, Category.assoc]

end OAI.NumberTheory.Transcendence.Deep.Weil
