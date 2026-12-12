module

public import OAI.NumberTheory.Transcendence.Geo.Affine.PairInduction
public import OAI.NumberTheory.Transcendence.Geo.Betti.PairCross
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB
public import OAI.NumberTheory.Transcendence.Geo.Affine.Excision
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision

/-! # Relative Künneth and stabilization

* `Cell.extKunBLeft`, `extKunBRight`, `PairBoundary.Admits.extKunB` isomorphisms;
  `PairBoundary.IsUnion.admits`.
* `TopAffine.PairVertex.stabilize` by positive loop generator.
  `StableArrow` is the stable pair quiver.
* To give a linear map on vertices one can equivalently use cell cohomology
  via `PairVertex.coord`.
* `PairVertex.Compatible.arrow`: compatible operations on cells commute
  with arrows; `PairVertex.uniform`: arrows fit into coefficient-uniform
  families, testing also against coefficient extensions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence

open Betti

namespace Cell


open Cx (GrTensor)
variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type)
  {X Y Z W : SFT S} (f : Y ⟶ X) (g : W ⟶ Z) {i j n : ℤ}

theorem PairBoundary.IsUnion.admits [BettiExcision] [CommRing R]
    {f : Y ⟶ X} {g : W ⟶ Z} [IsClosedImmersion f.hom] [IsClosedImmersion g.hom]
    {b : PairBoundary (SFT.prodFunctor S) f g} (hb : b.IsUnion) :
    b.Admits s R := by
  refine b.pull_tensorToPair_qiso _ ?_
  have h := BettiExcision.excision s R b.right b.left
    (SFT.prodMap f (𝟙 W)) (SFT.prodMap (𝟙 Y) g) (.inl hb.properExcision) b.pullback
  exact h.qiso

variable [KunB] [Field R]

def extKunBLeft (Z : SFT S) (n : ℤ) :
    GrTensor R (relCohom R (f.an s)) (cohom R (Z.pt s)) n ≃ₗ[R]
      relCohom R ((SFT.prodMap f (𝟙 Z)).an s) n :=
  Cx.GrTensor.congr (fun _ => (pairB s R _ f).symm)
    (fun _ => (singleB s R _ Z).symm) n ≪≫ₗ
    kunB s R _ _ n ≪≫ₗ pairLeftB s R n f Z

lemma extKunBLeft_mk (h : i+j=n) (x : relCohom R (f.an s) i) (y : cohom R (Z.pt s) j) :
    extKunBLeft s R f Z n (GrTensor.mk R h x y) = extCupBLeft s f Z h x y := by
  change pairLeftB s R n f Z (kunB s R _ _ n (Cx.GrTensor.congr
    (fun i => (pairB s R i f).symm) (fun j => (singleB s R j Z).symm) n _)) = _
  rw [Cx.GrTensor.congr_mk, kunB_mk, pairLeftB_crossB,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def extKunBRight (X : SFT S) (g : W ⟶ Z) (n : ℤ) :
    GrTensor R (cohom R (X.pt s)) (relCohom R (g.an s)) n ≃ₗ[R]
      relCohom R ((SFT.prodMap (𝟙 X) g).an s) n :=
  Cx.GrTensor.congr (fun _ => (singleB s R _ X).symm)
    (fun _ => (pairB s R _ g).symm) n ≪≫ₗ
    kunB s R _ _ n ≪≫ₗ pairRightB s R n X g

lemma extKunBRight_mk (h : i+j=n) (x : cohom R (X.pt s) i) (y : relCohom R (g.an s) j) :
    extKunBRight s R X g n (GrTensor.mk R h x y) = extCupBRight s X g h x y := by
  change pairRightB s R n X g (kunB s R _ _ n (Cx.GrTensor.congr
    (fun i => (singleB s R i X).symm) (fun j => (pairB s R j g).symm) n _)) = _
  rw [Cx.GrTensor.congr_mk, kunB_mk, pairRightB_crossB,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]


namespace PairBoundary.Admits
variable {s R f g} {b : PairBoundary (SFT.prodFunctor S) f g}

def extKunB (hb : b.Admits s R) (n : ℤ) :
    GrTensor R (relCohom R (f.an s)) (relCohom R (g.an s)) n ≃ₗ[R]
      relCohom R (b.toI.an s) n :=
  Cx.GrTensor.congr (fun _ => (pairB s R _ f).symm)
    (fun _ => (pairB s R _ g).symm) n ≪≫ₗ
    kunB s R _ _ n ≪≫ₗ hb.pairPairB n

lemma extKunB_mk (hb : b.Admits s R)
    (h : i+j=n) (x : relCohom R (f.an s) i) (y : relCohom R (g.an s) j) :
    hb.extKunB n (GrTensor.mk R h x y) = hb.extCupB h x y := by
  change hb.pairPairB n (kunB s R _ _ n (Cx.GrTensor.congr
    (fun i => (pairB s R i f).symm) (fun j => (pairB s R j g).symm) n _)) = _
  erw [Cx.GrTensor.congr_mk, kunB_mk, hb.pairPairB_crossB,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]


end PairBoundary.Admits

end Cell

namespace TopAffine.PairVertex
open Cell
variable {K : Type} [Field K] (s : K →+* ℂ) (R : Type) [Field R]

local notation "σ" => Sp.pt s

def stabGenerator : cohom R ((Gm K).pt σ) 1 :=
  singleB σ R 1 _ (Gm.hbBasis σ R ())

lemma stabGenerator_ne_zero : stabGenerator s R ≠ 0 :=
  (map_ne_zero_iff _ (singleB σ R 1 _).injective).mpr ((Gm.hbBasis σ R).ne_zero ())


def stabilize (V : PairVertex K) : V.H s R →ₗ[R] V.stab.H s R :=
  (extCupBLeft σ V.i (Gm K) rfl).flip (stabGenerator s R)

lemma stabilize_apply (V : PairVertex K) (x) :
    stabilize s R V x = extCupBLeft σ V.i (Gm K) rfl x (stabGenerator s R) := rfl

lemma stabilize_independent [KunB] (V : PairVertex K) (x : V.H s R) (y)
    (h : stabilize s R V x = V.fstPull s R y) : x = 0 := by
  unfold fstPull at h
  rw [stabilize_apply, ← extCupBLeft_const_one,
    ← extKunBLeft_mk, ← extKunBLeft_mk] at h
  have g := congrArg (Cx.GrTensor.π R (show V.n+1=_ from rfl))
    ((extKunBLeft σ R V.i (Gm K) _).injective h)
  rw [Cx.GrTensor.π_mk, Cx.GrTensor.mk_eq, Cx.GrTensor.π_ι_ne _ _ _ (by omega),
    TensorProduct.tmul_eq_zero_of_field] at g
  exact g.resolve_right (stabGenerator_ne_zero s R)

def stabilization [KunB] : Stabilization s R where
  map := stabilize s R
  independent := stabilize_independent s R

abbrev StableArrow [KunB] := Arrow (stabilization s R)

abbrev obj (V : PairVertex K) : Cell (SchFT K) := pair V.i

abbrev HB (V : PairVertex K) := V.obj.HB σ R V.n

abbrev pairIso (V : PairVertex K) : V.HB s R ≃ₗ[R] V.H s R := pairB σ R V.n V.i

def coord {V W : PairVertex K} (f : V.H s R →ₗ[R] W.H s R) :
    V.HB s R →ₗ[R] W.HB s R :=
  (W.pairIso s R).symm.toLinearMap ∘ₗ f ∘ₗ (V.pairIso s R).toLinearMap

lemma pairIso_coord {V W : PairVertex K} (f : V.H s R →ₗ[R] W.H s R) (x) :
    W.pairIso s R (coord s R f x) = f (V.pairIso s R x) :=
  LinearEquiv.apply_symm_apply ..

lemma coord_pull {X Y X' Y' : SchFT K}
    (i : Y ⟶ X) [IsClosedImmersion i.hom] (i' : Y' ⟶ X') [IsClosedImmersion i'.hom]
    (a : X' ⟶ X) (b : Y' ⟶ Y) (w : i' ≫ a = b ≫ i) (n t : ℤ) (x) :
    coord s R (V := of i n t) (W := of i' n t)
        (relPullH R _ _ _ _ (SFT.an_comm σ w) n) x =
      pullB σ R n (pairMap i' i b a w.symm) x :=
  (pairB σ R n i').symm_apply_eq.mpr (pairB_pullB σ R n i' i b a w.symm x).symm

lemma coord_triple {X Y Z : SchFT K}
    (j : Z ⟶ Y) [IsClosedImmersion j.hom] (i : Y ⟶ X) [IsClosedImmersion i.hom]
    (n t : ℤ) (x) :
    coord s R (V := of j n t) (W := of i (n+1) t)
        (δH R (i.an σ) rfl ∘ₗ πH R (j.an σ) n) x =
      δB σ R (singleMap i) rfl (pullB σ R n (inCone (singleMap j)) x) := by
  apply (pairB σ R (n+1) i).injective
  rw [pairB_δB, ← πH_pairB]
  exact pairIso_coord s R (V := of j n t) (W := of i (n+1) t)
    (δH R (i.an σ) rfl ∘ₗ πH R (j.an σ) n) x

abbrev stabIso (V : PairVertex K) :
    V.obj ⊗ single (Gm K) ≅ V.stab.obj :=
  tensorPairSingleIso (SFT.prodFunctor _) V.i (Gm K)

lemma coord_stabilize (V : PairVertex K) (x) :
    coord s R (stabilize s R V) x =
      pullB σ R (V.n+1) V.stabIso.inv
        (crossB σ R rfl x (Gm.hbBasis σ R ())) := by
  apply (V.stab.pairIso s R).injective
  rw [pairIso_coord, stabilize_apply]
  exact (pairLeftB_crossB σ rfl x (Gm.hbBasis σ R ())).symm


variable {V W : PairVertex K}

/-- Any natural transformation on cell cohomology commuting with shift and
stabilization transports arrows. Here we allow even additive transformations
into another coefficient system. -/
structure Compatible {R R' : Type} [Field R] [Field R']
    (a : ∀ (X : Cell (SchFT K)) (n _t : ℤ), X.HB σ R n →+ X.HB σ R' n) : Prop where
  pull {X Y} (f : X ⟶ Y) (n t : ℤ) (x) :
    a X n t (pullB σ R n f x) = pullB σ R' n f (a Y n t x)
  shift (X) {n d i} (h : d+n=i) (t : ℤ) (x) :
    a X n t (X.shiftB σ R h x) = X.shiftB σ R' h (a (X.shift d) i t x)
  stab (X) (n t) (x) :
    a (X ⊗ single (Gm K)) (n+1) (t+1)
        (crossB σ R (show n+1=n+1 from rfl) x (Gm.hbBasis σ R ())) =
      crossB σ R' rfl (a X n t x) (Gm.hbBasis σ R' ())


abbrev Family (V W : PairVertex K) :=
  ∀ R : Type, [Field R] → (V.H s R →ₗ[R] W.H s R)

variable {s R} {R' : Type} [Field R']

lemma Compatible.δ {a : ∀ (X : Cell (SchFT K)) (n _t : ℤ), X.HB σ R n →+ X.HB σ R' n}
    (ha : Compatible s a)
    {X Y : Cell (SchFT K)} (f : X ⟶ Y) {i j : ℤ} (h : i+1=j) (t : ℤ) (x) :
    a (cone f) j t (δB σ R f h x) = δB σ R' f h (a X i t x) := by
  obtain ⟨x,rfl⟩ := (X.shiftB σ R (show 1+i=j by omega)).surjective x
  rw [ha.shift]
  unfold δB shiftB
  rw [δS_eq, δS_eq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_neg]
  exact congrArg Neg.neg (ha.pull ..)

variable [KunB]

structure UniformArrow (g : Family s V W) : Prop where
  arrow (R : Type) [Field R] : StableArrow s R V W (g R)
  natural {R R' : Type} [Field R] [Field R']
    {a : ∀ (X : Cell (SchFT K)) (n _t : ℤ), X.HB σ R n →+ X.HB σ R' n}
    (ha : Compatible s a) (x) :
    a W.obj W.n W.t (coord s R (g R) x) = coord s R' (g R') (a V.obj V.n V.t x)

lemma uniform {f : V.H s R →ₗ[R] W.H s R} (hf : StableArrow s R V W f) :
    ∃ g, UniformArrow g ∧ g R = f := by
  cases hf with
  | pull i i' f g w n t =>
    refine ⟨fun R _ => relPullH R _ _ _ _ (SFT.an_comm σ w) n,
      ⟨fun _ _ => .pull i i' f g w n t, ?_⟩, rfl⟩
    intro R₁ R₂ _ _ c hc x
    rw [coord_pull _ _ _ _ _ _ w, coord_pull _ _ _ _ _ _ w]
    exact hc.pull (pairMap i' i g f w.symm) n t x
  | triple j i n t =>
    refine ⟨fun R _ => δH R (i.an σ) rfl ∘ₗ πH R (j.an σ) n,
      ⟨fun _ _ => .triple j i n t, ?_⟩, rfl⟩
    intro R₁ R₂ _ _ c hc x
    rw [coord_triple, coord_triple]
    erw [hc.δ, hc.pull]
  | stabilize V =>
    refine ⟨fun R _ => stabilize s R V,
      ⟨fun _ _ => Arrow.stabilize V, ?_⟩, rfl⟩
    intro R₁ R₂ _ _ c hc x
    rw [coord_stabilize, coord_stabilize, hc.pull, hc.stab]


lemma Compatible.arrow
    {a : ∀ (X : Cell (SchFT K)) (n _t : ℤ), X.HB σ R n →+ X.HB σ R n}
    (ha : Compatible s a) {f : V.H s R →ₗ[R] W.H s R}
    (hf : StableArrow s R V W f) (x) :
    a W.obj W.n W.t (coord s R f x) = coord s R f (a V.obj V.n V.t x) := by
  obtain ⟨g,hg,rfl⟩ := uniform hf
  exact hg.natural ha x

omit [KunB] in
lemma compatible_post (r : R →+* R') :
    Compatible s (fun X n _ => X.postS (SFT.anFunctor σ) n r.toAddMonoidHom) where
  pull _ _ _ _ := postS_pullS ..
  shift _ _ _ _ _ _ _ := (shiftS_postS ..).symm
  stab _ _ _ _ := by
    unfold crossB; rw [postS_crossS, Gm.post_hbBasis]

end TopAffine.PairVertex

end OAI.NumberTheory.Transcendence
