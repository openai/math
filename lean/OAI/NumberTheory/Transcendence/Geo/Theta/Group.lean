module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Equations
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Group law and uniformization on the prepared theta variety

Work on a smooth connected base, after the shrink of Equations.lean.
Construct subtraction morphism via Segre. Obtain group laws and torsion
sections globally by density in smooth families. Obtain analytic
uniformization locally.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry PSpace CategoryTheory Limits OAI.NumberTheory.Transcendence.Analytic Filter Topology

/-! ## Density lifts in smooth families -/

namespace AlgebraicGeometry

variable {S X Y : Scheme.{0}} {K : Type} [Field K]

def Scheme.DenseTest (D : Set (S.pt K)) : Prop :=
  Dense (pt.support '' D)

variable {D : Set (S.pt K)} [IsAlgClosed K]

lemma Scheme.DenseTest.lift (h : Scheme.DenseTest D) (Z : SFT S) [Smooth Z.π] :
    DenseRange (fun x : Σ s : D, Z.pt s.val => x.2.val.support) := by
  refine dense_iff_inter_open.mpr fun U hU hn => ?_
  obtain ⟨_,hy,s,hs,rfl⟩ := dense_iff_inter_open.mp h _
    (Z.π.isOpenMap U hU) (hn.image _)
  obtain ⟨x,hx⟩ := Z.π.exists_geom_of_image s hy hU.isLocallyClosed
  exact ⟨_,hx,⟨⟨s,hs⟩,x⟩,rfl⟩

variable [IsReduced S]

lemma Scheme.DenseTest.ext (h : Scheme.DenseTest D) {Z W : SFT S} [Smooth Z.π]
    {f g : Z ⟶ W} (he : ∀ s ∈ D, ∀ x : Z.pt s, f.pt x = g.pt x) : f = g :=
  have := Smooth.isReduced Z.π
  SFT.Hom.ext (Scheme.Hom.ext_geom_dense W.π (f.over.trans g.over.symm)
    (fun x : Σ s : D, Z.pt s.val => x.2.val) (h.lift _) fun x =>
      congrArg Subtype.val (he _ x.1.property x.2))

lemma Scheme.DenseTest.factor (h : Scheme.DenseTest D)
    (j : X ⟶ Y) [IsClosedImmersion j] {Z : SFT S} [Smooth Z.π]
    (f : Z.X ⟶ Y) (he : ∀ s ∈ D, ∀ x : Z.pt s, f.pt x.val ∈ Set.range j.pt) :
    ∃ g : Z.X ⟶ X, g ≫ j = f := by
  have := Smooth.isReduced Z.π
  apply IsClosedImmersion.exists_lift_of_reduced
  rintro _ ⟨x,rfl⟩
  refine (h.lift Z).induction_on x
    (j.isClosedEmbedding.isClosed_range.preimage f.continuous) (fun p => ?_)
  obtain ⟨y,hy⟩ := he _ p.1.property p.2
  exact ⟨y.support, congrArg Scheme.pt.support hy⟩

lemma Scheme.DenseTest.factor_embedded {ι : Type} [Finite ι] (h : Scheme.DenseTest D)
    (Z : Embedded S ι) {W : SFT S} [Smooth W.π] (f : W.X ⟶ PSpace ι)
    (he : ∀ s ∈ D, ∀ x : W.pt s, f.pt x.val ∈ Z.image s) :
    ∃ g : W ⟶ Z.sft, g.hom ≫ Z.j = f := by
  obtain ⟨g,hg⟩ := h.factor (prod.lift Z.π Z.j) (prod.lift W.π f) (by
    intro s hs x
    obtain ⟨z,hz⟩ := he _ hs x
    refine ⟨z.val, Scheme.pt.ext ?_⟩
    change z.val.hom ≫ _ = x.val.hom ≫ _
    rw [prod.comp_lift, prod.comp_lift]
    exact congrArg₂ _ (congrArg Scheme.pt.hom (z.property.trans x.property.symm))
      (congrArg Scheme.pt.hom hz))
  exact ⟨⟨g, by simpa only [Category.assoc, prod.lift_fst, prod.lift_snd] using hg =≫ prod.fst⟩, by simpa only [Category.assoc, prod.lift_fst, prod.lift_snd] using hg =≫ prod.snd⟩

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {Z W : SFT S}

structure SubLaw (Z : SFT S) where
  e : base S ⟶ Z
  sub : Z.prod Z ⟶ Z

namespace SubLaw

variable (L : SubLaw Z) {R : Type} [CommRing R] {s : S.pt R}

def zero (s : S.pt R) := L.e.pt (basePt s)
def neg (x : Z.pt s) := L.sub.pt (pairPt (L.zero s) x)
def add (x y : Z.pt s) := L.sub.pt (pairPt x (L.neg y))

structure Chart {E : Type} [AddCommGroup E] (f : E → Z.pt s) : Prop where
  surjective : Function.Surjective f
  zero : f 0 = L.zero s
  sub (x y) : f (x-y) = L.sub.pt (pairPt (f x) (f y))

structure Valid (s : S.pt R) : Prop where
  assoc (x y z : Z.pt s) : L.add (L.add x y) z = L.add x (L.add y z)
  comm (x y : Z.pt s) : L.add x y = L.add y x
  id (x : Z.pt s) : L.add (L.zero s) x = x
  inv (x : Z.pt s) : L.add (L.neg x) x = L.zero s

section
variable {L} {E : Type} [AddCommGroup E] {f : E → Z.pt s}

lemma Chart.neg (h : L.Chart f) (x) : f (-x) = L.neg (f x) := by
  rw [← zero_sub, h.sub, h.zero, SubLaw.neg]

lemma Chart.add (h : L.Chart f) (x y) : f (x+y) = L.add (f x) (f y) := by
  rw [← sub_neg_eq_add, h.sub, h.neg, SubLaw.add]

lemma Chart.valid (h : L.Chart f) : L.Valid s := by
  constructor
  · rintro x y z
    obtain ⟨_,rfl⟩ := h.surjective x
    obtain ⟨_,rfl⟩ := h.surjective y
    obtain ⟨_,rfl⟩ := h.surjective z
    simp [← h.add, add_assoc]
  · rintro x y
    obtain ⟨_,rfl⟩ := h.surjective y
    obtain ⟨_,rfl⟩ := h.surjective x
    simp [← h.add, add_comm]
  · intro x
    obtain ⟨_,rfl⟩ := h.surjective x
    rw [← h.zero, ← h.add, zero_add]
  · intro x
    obtain ⟨_,rfl⟩ := h.surjective x
    rw [← h.neg, ← h.add, neg_add_cancel, h.zero]

end

def IsGroup : Prop := ∀ {R : Type} [CommRing R] (s : S.pt R), L.Valid s

def Zm : W ⟶ Z := W.toBase ≫ L.e
def Nm (f : W ⟶ Z) := pair L.Zm f ≫ L.sub
def Am (f g : W ⟶ Z) := pair f (L.Nm g) ≫ L.sub

@[simp] lemma Zm_pt (x : W.pt s) : L.Zm.pt x = L.zero s := by
  rw [Zm, pt_comp, basePt_unique (W.toBase.pt x), zero]

@[simp] lemma Nm_pt (f : W ⟶ Z) (x : W.pt s) : (L.Nm f).pt x = L.neg (f.pt x) := by
  simp [Nm, neg]

@[simp] lemma Am_pt (f g : W ⟶ Z) (x : W.pt s) :
    (L.Am f g).pt x = L.add (f.pt x) (g.pt x) := by
  simp [Am, add]

local instance prodSmooth {X Y : SFT S} [Smooth X.π] [Smooth Y.π] :
    Smooth (X.prod Y).π := by
  change Smooth (pullback.fst X.π Y.π ≫ X.π)
  infer_instance

lemma isGroup [Smooth Z.π] [IsReduced S] {K : Type} [Field K] [IsAlgClosed K]
    {D : Set (S.pt K)} (hd : Scheme.DenseTest D) (hv : ∀ s ∈ D, L.Valid s) :
    L.IsGroup := by
  intro R _ s
  constructor
  · let X := fst Z (Z.prod Z)
    let Y := snd Z _ ≫ fst Z Z
    let U := snd Z _ ≫ snd Z Z
    have e : L.Am (L.Am X Y) U = L.Am X (L.Am Y U) :=
      hd.ext fun s hs x => by simp only [Am_pt]; exact (hv s hs).assoc ..
    intro x y z
    simpa [X,Y,U] using congrArg (·.pt (pairPt x (pairPt y z))) e
  · have e : L.Am (fst Z Z) (snd Z Z) = L.Am (snd Z Z) (fst Z Z) :=
      hd.ext fun s hs x => by simp only [Am_pt]; exact (hv s hs).comm ..
    intro x y
    simpa using congrArg (·.pt (pairPt x y)) e
  · have e : L.Am L.Zm (𝟙 Z) = 𝟙 Z := hd.ext fun s hs x => by simp [(hv s hs).id]
    intro x
    simpa using congrArg (·.pt x) e
  · have e : L.Am (L.Nm (𝟙 Z)) (𝟙 Z) = L.Zm := hd.ext fun s hs x => by simp [(hv s hs).inv]
    intro x
    simpa using congrArg (·.pt x) e

def group (h : L.IsGroup) : AGp S where
  alg := Z
  grp s :=
    letI : Zero (Z.pt s) := ⟨L.zero s⟩
    letI : Add (Z.pt s) := ⟨L.add⟩
    letI : Neg (Z.pt s) := ⟨L.neg⟩
    { zero := L.zero s
      add := L.add
      neg := L.neg
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := (h s).assoc
      zero_add := (h s).id
      add_zero x := ((h s).comm ..).trans ((h s).id x)
      neg_add_cancel := (h s).inv
      add_comm := (h s).comm }
  naturality {R R'} _ _ {s s'} φ e x y := by
    subst s'
    change (L.add x y).map φ = L.add (x.map φ) (y.map φ)
    simp only [add, neg, zero, ← SFT.Hom.pt_map, map_pairPt, basePt_unique ((basePt s).map φ)]

end SubLaw
end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.Theta.Power

open AlgebraicGeometry.SFT Exponential.Siegel
open scoped Matrix.Norms.Elementwise

variable {S : Scheme.{0}} {g : ℕ} {P : Power g} {E : S.pt ℂ → Mat g → Prop}

/-- Relative theta model realizing fibers `E`. -/
structure FamilyModel (P : Power g) (E : S.pt ℂ → Mat g → Prop) where
  A : AGp S
  av : A.AbVar
  dim : ∀ x, A.alg.π.rdim x = g
  j : A.alg.X ⟶ PSpace P.K
  closed : IsClosedImmersion (prod.lift A.alg.π j)
  level : Idx g → (base S ⟶ A.alg)
  three (i : Idx g) (s : S.pt ℂ) :
    (3 : ℕ) • (A.rawEquiv s).symm ((level i).pt (basePt s)) = 0
  good {s t} : E s t → P.Good t
  f {s t} : E s t → Vec g →+ A.pt s
  eq {s t} (h : E s t) (z) : j.pt (f h z).val = (good h).proj z
  level_eq {s t} (h : E s t) (i : Idx g) :
    (A.rawEquiv s).symm ((level i).pt (basePt s)) = f h (tors t (third (some i)))

structure Ready (Z : Embedded S P.K) (E : S.pt ℂ → Mat g → Prop) : Prop where
  dense : Scheme.DenseTest {s | ∃ t, E s t}
  smooth : Smooth Z.π
  dim : ∀ x, Z.π.rdim x = g
  geo : GeometricallyConnected Z.π
  good {s t} : E s t → P.Good t
  covers {s t} (h : E s t) : Set.range (good h).proj = Z.image s
  level (i : Option (Idx g)) :
    ∃ j : S ⟶ PSpace P.K, ∀ s t (h : E s t), j.pt s = (good h).proj (tors t (third i))
  pair :
    ∃ (D : ℕ) (j : (Z.sft.prod Z.sft).X ⟶ PSpace P.Output),
      ∀ s t (h : E s t) (x y : Z.sft.pt s) z w,
        Z.incl x = (good h).proj z → Z.incl y = (good h).proj w →
        Rep (j.pt (pairPt x y).val) (P.Fadd t D z w)

private abbrev Tail (P : Power g) := P.K × P.K × P.K

private lemma exists_pair {t} (h : P.Good t) (D : ℕ) (z w) :
    ∃ x : (PSpace P.K ⨯ PSpace P.Tail).pt ℂ,
      Scheme.Hom.pt prod.fst x = h.proj (z-w) ∧
      Rep ((segre _ _).pt x) (P.Fadd t D z w) := by
  let v (p : P.Tail) := P.F t (z+w) p.1 * (P.F t z p.2.1 ^ (D-2) * P.F t w p.2.2 ^ (D-2))
  have ne : v ≠ 0 := by
    intro e
    have hn := h.F_ne
    apply tuple_ne D (hn (z-w)) (hn (z+w)) (hn z) (hn w)
    funext p
    change _ * v p.2 = 0
    rw [e,Pi.zero_apply,mul_zero]
  obtain ⟨y,hy⟩ := (CP.unimod_iff_ne_zero.mpr ne).exists_pt
  refine ⟨⟨prod.lift _ y.hom⟩, Scheme.pt.ext (prod.lift_fst ..), rep_iff_hasCoords.mpr ?_⟩
  rw [show P.Fadd t D z w = fun p => P.F t (z-w) p.1 * v p.2 from rfl]
  simp only [map_mul]
  exact (h.rep _).hasCoords.segre hy.hasCoords

namespace Ready

variable {Z : Embedded S P.K} (r : Ready Z E) {s : S.pt ℂ} {t : Mat g}

private lemma mem (h : E s t) (z) : (r.good h).proj z ∈ Z.image s :=
  r.covers h ▸ Set.mem_range_self z

private def f (h : E s t) (z : Vec g) : Z.sft.pt s := (r.mem h z).choose

private lemma incl (h : E s t) (z) : Z.incl (r.f h z) = (r.good h).proj z :=
  (r.mem h z).choose_spec

private lemma surj (h : E s t) : Function.Surjective (r.f h) :=
  Embedded.surjective_of_range (r.covers h) (r.incl h)

variable [IsReduced S]

local instance : Smooth (base S).π := inferInstanceAs (Smooth (𝟙 S))

private lemma lev (i : Option (Idx g)) :
    ∃ l : base S ⟶ Z.sft, ∀ s t (h : E s t),
      l.pt (basePt s) = r.f h (tors t (third i)) := by
  obtain ⟨j,hj⟩ := r.level i
  obtain ⟨l,e⟩ := r.dense.factor_embedded Z (W := base S) j (by
    rintro s ⟨t,h⟩ x
    rw [basePt_unique x, show (basePt s).val = s from rfl, hj s t h]
    exact r.mem h _)
  refine ⟨l,fun s t h => Z.injective_incl _ ?_⟩
  rw [r.incl, ← hj s t h]
  exact (Scheme.pt.pt_comp _ _ _).symm.trans (by rw [e]; rfl)

private lemma sub :
    ∃ g : Z.sft.prod Z.sft ⟶ Z.sft, ∀ s t (h : E s t) z w,
      g.pt (pairPt (r.f h z) (r.f h w)) = r.f h (z-w) := by
  have : Smooth Z.sft.π := r.smooth
  have : Smooth (Z.sft.prod Z.sft).π := AGp.SubLaw.prodSmooth
  obtain ⟨d,j,hj⟩ := r.pair
  have hp {s t} (h : E s t) (z w) :
      ∃ x, (segre P.K P.Tail).pt x = j.pt (pairPt (r.f h z) (r.f h w)).val ∧
        Scheme.Hom.pt prod.fst x = Z.incl (r.f h (z-w)) :=
    let ⟨x,hx,hrep⟩ := exists_pair (r.good h) d z w
    ⟨x,hrep.unique (hj _ _ h _ _ _ _ (r.incl ..) (r.incl ..)),hx.trans (r.incl ..).symm⟩
  have allp {s t} (h : E s t) (x : (Z.sft.prod Z.sft).pt s) :
      ∃ z w, pairPt (r.f h z) (r.f h w) = x :=
    let ⟨z,hz⟩ := r.surj h ((fst _ _).pt x)
    let ⟨w,hw⟩ := r.surj h ((snd _ _).pt x)
    ⟨z,w,by rw [hz,hw,pairPt_fst_snd]⟩
  obtain ⟨k,hk⟩ := r.dense.factor (segre P.K P.Tail) j (by
    rintro s ⟨t,h⟩ x
    obtain ⟨z,w,rfl⟩ := allp h x
    exact (hp h z w).imp fun _ => And.left)
  have he {s t} (h : E s t) (z w) :
      (k ≫ prod.fst).pt (pairPt (r.f h z) (r.f h w)).val = Z.incl (r.f h (z-w)) := by
    obtain ⟨x,hx,hf⟩ := hp h z w
    rw [← hk, Scheme.pt.pt_comp] at hx
    rw [Scheme.pt.pt_comp, ← (segre _ _).pt_injective hx]
    exact hf
  obtain ⟨g,hg⟩ := r.dense.factor_embedded Z (k ≫ prod.fst) (by
    rintro s ⟨t,h⟩ x
    obtain ⟨z,w,rfl⟩ := allp h x
    exact ⟨_, (he h z w).symm⟩)
  refine ⟨g,fun s t h z w => Z.injective_incl _ ?_⟩
  rw [← he h, ← hg, Scheme.pt.pt_comp]
  rfl

private lemma law :
    ∃ L : AGp.SubLaw Z.sft, ∀ s t (h : E s t), L.Chart (r.f h) := by
  obtain ⟨e,he⟩ := r.lev none
  obtain ⟨g,hg⟩ := r.sub
  refine ⟨⟨e,g⟩,fun s t h => ⟨r.surj h, ?_, fun x y => (hg s t h x y).symm⟩⟩
  simpa [third] using! (he s t h).symm

omit [IsReduced S] in
lemma third_val (i : Idx g) :
    rat (third (some i)) = (3 : ℝ)⁻¹ • (Pi.single i 1 : Coord g) := by
  ext j
  by_cases hj : j = i <;> simp [rat, third, hj]

omit [IsReduced S] in
private lemma three (L : AGp.SubLaw Z.sft) {s t} (h : E s t) (hc : L.Chart (r.f h)) (i : Idx g) :
    let x := r.f h (tors t (third (some i)))
    L.add (L.add x x) x = L.zero s := by
  dsimp only
  rw [← hc.add, ← hc.add, ← hc.zero]
  apply Z.injective_incl s
  rw [r.incl,r.incl,(r.good h).proj_eq_iff, sub_zero]
  refine ⟨Pi.single i 1, ?_⟩
  change WReal t (int _) = WReal t (rat _) + WReal t (rat _) + WReal t (rat _)
  rw [← map_add, ← map_add, third_val]
  congr 1
  ext j
  by_cases hj : j = i <;> norm_num [int, hj]

include r in
lemma model : Nonempty (FamilyModel P E) := by
  have : Smooth Z.sft.π := r.smooth
  obtain ⟨L,hc⟩ := r.law
  have hL : L.IsGroup := L.isGroup r.dense (by rintro s ⟨t,h⟩; exact (hc _ _ h).valid)
  let A := L.group hL
  choose l hl using fun i => r.lev (some i)
  have hav : A.AbVar := ⟨⟨r.smooth,r.geo⟩,inferInstanceAs (IsProjective Z.π)⟩
  let F {s t} (h : E s t) : Vec g →+ A.pt s :=
    .mk' (r.f h) (hc s t h).add
  refine ⟨A,hav,r.dim,Z.j,Z.closed,l,?_,r.good,F,
    fun h z => r.incl h z, fun h i => hl i _ _ h⟩
  intro i s
  have e : L.Am (L.Am (l i) (l i)) (l i) = L.Zm := by
    apply r.dense.ext
    rintro s ⟨t,h⟩ x
    rw [L.Am_pt,L.Am_pt,L.Zm_pt,basePt_unique x,hl i s t h]
    exact r.three L h (hc s t h) i
  rw [show (3:ℕ) = 2 + 1 from rfl, add_smul, one_smul, two_smul]
  simpa using! congrArg (·.pt (basePt s)) e

end Ready
end OAI.NumberTheory.Transcendence.Theta.Power
