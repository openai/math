module

public import OAI.NumberTheory.Transcendence.Geo.Along.Pull
public import OAI.NumberTheory.Transcendence.Lefschetz.HSOps

/-! # Pullback along base change for Betti cohomology with diagrams

`Cell.Along.pullS` on HS for any comparison of diagrams.

Used both on individual fibres (`Along.pullB`) and on probes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open SFT (baseChangeFunctor)

namespace OAI.NumberTheory.Transcendence.Cell.Along

open Betti

attribute [local implicit_reducible] SFT.baseChangeFunctor

universe u

variable {S T U : Scheme.{u}}
  {A A' : Cell (SFT S)} {B B' : Cell (SFT T)} {C : Cell (SFT U)}
  {u u' : S ⟶ T} {v : T ⟶ U}
  {F F' : SFT S ⥤ TopCat.{0}} {G G' : SFT T ⥤ TopCat.{0}} {H : SFT U ⥤ TopCat.{0}}

/-- Pullback on singular cohomology given an arrow along base change and
a comparison of diagrams. -/
def pullS (f : Along A B u) (R : Type) [Ring R] (i : ℤ)
    (τ : baseChangeFunctor u ⋙ F ⟶ G) :
    B.HS G R i →ₗ[R] A.HS F R i :=
  (f.pull (P := via F R) (viaPull R τ)).HLinear
    (f.pull_linear (viaPull_linear R τ)) i

variable (R : Type) [Ring R] (i : ℤ) (τ : baseChangeFunctor u ⋙ F ⟶ G)

lemma pullS_apply (f : Along A B u) (x) :
    f.pullS R i τ x = (f.pull (P := via F R) (viaPull R τ)).H i x := rfl

lemma pullS_eq (f : Along A B u) (x) :
    f.pullS R i τ x = Cell.pullS F R i f.hom
      ((B.mapS (baseChangeFunctor u) F R i).symm (B.natS R i τ x)) := by
  rw [pullS_apply, pull_eq, Cx.Hom.comp_H, cohAlong, Cx.Hom.comp_H]; rfl

lemma pullS_bc (B : Cell (SFT T)) (x) :
    (B.bc u).pullS R i τ x =
      (B.mapS (baseChangeFunctor u) F R i).symm (B.natS R i τ x) := by
  rw [pullS_eq, bc_hom, Cell.pullS_id]; rfl

lemma pullS_congr (f : Along A B u)
    (τ' : baseChangeFunctor u ⋙ F ⟶ G)
    (h : ∀ i, τ.app (B.X i) = τ'.app (B.X i)) :
    f.pullS R i τ = f.pullS R i τ' := by
  ext
  rw [pullS_eq, pullS_eq, B.natS_congr R i h]

lemma IsCart.bijective_pullS_of_natS {f : Along A B u} (hf : f.IsCart)
    (h : Function.Bijective (B.natS R i τ)) :
    Function.Bijective (f.pullS R i τ) := by
  rw [funext (pullS_eq R i τ f)]
  have : IsIso f.hom := hf
  exact (Cell.pullS_bijective_of_isIso ..).comp
    ((LinearEquiv.bijective _).comp h)

lemma IsCart.bijective_pullS {f : Along A B u} (hf : f.IsCart) [IsIso τ] :
    Function.Bijective (f.pullS R i τ) :=
  hf.bijective_pullS_of_natS R i τ (natS_bijective_of_isIso ..)

lemma pullS_lcomp (f : Along A B u) (a : A' ⟶ A) (x) :
    (f.lcomp a).pullS R i τ x = Cell.pullS F R i a (f.pullS R i τ x) := by
  rw [pullS_apply, pull_lcomp, Cx.Hom.comp_H]; rfl

lemma pullS_rcomp (f : Along A B u) (b : B ⟶ B') (x) :
    (f.rcomp b).pullS R i τ x = f.pullS R i τ (Cell.pullS G R i b x) := by
  rw [pullS_apply, pull_rcomp, Cx.Hom.comp_H]; rfl

lemma Comm.pullS {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) (x) :
    Cell.pullS F R i a (g.pullS R i τ x) = f.pullS R i τ (Cell.pullS G R i b x) := by
  rw [← pullS_lcomp, ← pullS_rcomp, h.eq]

@[simp] lemma pullS_zero : (0 : Along A B u).pullS R i τ = 0 := by
  ext; simp [pullS_apply]

@[simp] lemma pullS_add (f g : Along A B u) :
    (f+g).pullS R i τ = f.pullS R i τ + g.pullS R i τ := by
  ext; simp [pullS_apply]

def pullSAdd : Along A B u →+ (B.HS G R i →ₗ[R] A.HS F R i) where
  toFun f := f.pullS R i τ
  map_zero' := pullS_zero ..
  map_add' := pullS_add R i τ

@[simp] lemma pullSAdd_apply (f : Along A B u) :
    pullSAdd R i τ f = f.pullS R i τ := rfl

variable {R} in
lemma postS_pullS (f : Along A B u) {R' : Type} [Ring R'] (a : R →+ R') (x) :
    A.postS F i a (f.pullS R i τ x) = f.pullS R' i τ (B.postS G i a x) := by
  rw [postS_apply, pullS_apply, pullS_apply, postS_apply]
  exact Cx.square_H_apply (pull_square _ _ _ _ _ (fun _ ↦ rfl)) x

private lemma pull_diamond
    {X Y Z W : TopCat.{0}}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : Y ⟶ W} {g' : Z ⟶ W}
    (h : f ≫ f' = g ≫ g') :
    (Betti.pull R f.hom).comp (Betti.pull R f'.hom) =
      (Betti.pull R g.hom).comp (Betti.pull R g'.hom) := by
  rw [← Betti.pull_comp, ← Betti.pull_comp]
  exact congrArg (fun p => Betti.pull R (TopCat.Hom.hom p)) h

lemma natS_pullS (f : Along A B u)
    (τ' : baseChangeFunctor u ⋙ F' ⟶ G') (a : F' ⟶ F) (b : G' ⟶ G)
    (h : ∀ X, a.app (X.baseChange u) ≫ τ.app X = τ'.app X ≫ b.app X) (x) :
    A.natS R i a (f.pullS R i τ x) = f.pullS R i τ' (B.natS R i b x) := by
  rw [natS_apply, pullS_apply, pullS_apply, natS_apply]
  exact Cx.square_H_apply (pull_square _ _ _ _ _ (fun X ↦ pull_diamond R (h X))) x

lemma pullS_comp' (f : Along A B u) (g : Along B C v) (w : S ⟶ U) (e : u ≫ v = w)
    (ν : baseChangeFunctor v ⋙ G ⟶ H)
    (ω : baseChangeFunctor w ⋙ F ⟶ H)
    (h : ∀ X, τ.app (X.baseChange v) ≫ ν.app X =
      F.map (X.baseChangeCompIso u v w e).hom ≫ ω.app X)
    (x) :
    (f.comp' g w e).pullS R i ω x = f.pullS R i τ (g.pullS R i ν x) := by
  have hcomp := pull_comp' (P := via F R) (Q := via G R) (R := via H R)
    f g w e (viaPull R τ) (viaPull R ν) (viaPull R ω)
    (fun X ↦ pull_diamond R (h X))
  rw [pullS_apply, hcomp, Cx.Hom.comp_H]
  rfl

lemma pullS_comp (f : Along A B u) (g : Along B C v)
    (ν : baseChangeFunctor v ⋙ G ⟶ H)
    (ω : baseChangeFunctor (u ≫ v) ⋙ F ⟶ H)
    (h : ∀ X, τ.app (X.baseChange v) ≫ ν.app X =
      F.map (X.baseChangeCompIso u v _ rfl).hom ≫ ω.app X)
    (x) :
    (f.comp g).pullS R i ω x = f.pullS R i τ (g.pullS R i ν x) :=
  pullS_comp' R i τ f g _ rfl ν ω h x

lemma pullS_cast (f : Along A B u) (e : u = u')
    (τ' : baseChangeFunctor u' ⋙ F ⟶ G) (h : (e ▸ τ) = τ') :
    (f.cast e).pullS R i τ' = f.pullS R i τ := by
  subst u'; subst τ'; rw [cast_rfl]

lemma pullS_vert (a : A ⟶ A') (ψ : baseChangeFunctor (𝟙 S) ⋙ F ⟶ F)
    (h : ∀ X, ψ.app X = F.map X.baseChangeIdIso.hom) :
    (vert a).pullS R i ψ = Cell.pullS F R i a := by
  ext
  rw [pullS_apply, pull_vert _ _
    (fun X ↦ congrArg (fun p => Betti.pull R (TopCat.Hom.hom p)) (h X))]
  rfl

lemma pullS_id (A : Cell (SFT S)) (ψ : baseChangeFunctor (𝟙 S) ⋙ F ⟶ F)
    (h : ∀ X, ψ.app X = F.map X.baseChangeIdIso.hom) :
    (id A).pullS R i ψ = LinearMap.id :=
  (pullS_vert R i (𝟙 A) ψ h).trans (Cell.pullS_id ..)

lemma shiftS_pullS (f : Along A B u) {s j : ℤ} (h : s + j = i) (x) :
    A.shiftS F R h ((f.shift s).pullS R i τ x) =
      f.pullS R j τ (B.shiftS G R h x) := by
  rw [shiftS_apply, pullS_apply, HShift_pull]; rfl

lemma δS_pullS (f : Along A B u) (g : Along A' B' u)
    (a : A ⟶ A') (b : B ⟶ B') (h : f.Comm g a b) {j : ℤ} (e : i+1=j) (x) :
    δS F R a e (f.pullS R i τ x) =
      (cone a b f g h).pullS R j τ (δS G R b e x) :=
  DFunLike.congr_fun ((coneLES_pull (P := via F R) (viaPull R τ) h).comm_δ e) x

private lemma pull_triangle {X Y W : TopCat.{0}} {f : X ⟶ Y} {g : Y ⟶ W} {a : X ⟶ W}
    (h : f ≫ g = a) :
    (Betti.pull R f.hom).comp (Betti.pull R g.hom) = Betti.pull R a.hom := by
  subst a; exact (Betti.pull_comp _ _).symm

section SinglePair

variable {X X' : SFT S} {Y Y' : SFT T}

private lemma pullObj_eq
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) (p : F.obj X ⟶ G.obj Y)
    (hp : F.map (SFT.liftBC u f hf) ≫ τ.app Y = p) :
    pullObj (P := via F R) (viaPull R τ) f hf = Betti.pull R p.hom :=
  pull_triangle R hp

lemma singleS_pullS
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) (p : F.obj X ⟶ G.obj Y)
    (hp : F.map (SFT.liftBC u f hf) ≫ τ.app Y = p) (x) :
    singleS F R i X ((single u f hf).pullS R i τ x) =
      pullH R p.hom i (singleS G R i Y x) := by
  rw [singleS_apply, pullS_apply, Cx.square_H_apply (pull_single ..),
    pullObj_eq R τ f hf p hp]; rfl

lemma pairS_pullS (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (h : a.hom ≫ g = f ≫ b.hom)
    (p : F.obj X ⟶ G.obj Y) (q : F.obj X' ⟶ G.obj Y')
    (hp : F.map (SFT.liftBC u f hf) ≫ τ.app Y = p)
    (hq : F.map (SFT.liftBC u g hg) ≫ τ.app Y' = q)
    (w) (x) :
    pairS F R i a ((pair u a b f g hf hg h).pullS R i τ x) =
      relPullH R _ _ q.hom p.hom w i (pairS G R i b x) := by
  rw [pairS_apply, pullS_apply,
    Cx.square_H_apply (pull_pair_eq _ _ _ _ _ _ _ _ _ _
      (pullObj_eq R τ _ _ p hp) (pullObj_eq R τ _ _ q hq))]
  rfl

lemma singleS_pullS_cart (c : SFT.Cart u X Y) (p : F.obj X ⟶ G.obj Y)
    (hp : F.map (c.iso (Y.cart u)).hom ≫ τ.app Y = p) (x) :
    singleS F R i X ((singleCart c).pullS R i τ x) =
      pullH R p.hom i (singleS G R i Y x) :=
  singleS_pullS R i τ c.hom c.over p (by rw [c.liftBC_eq]; exact hp) x

lemma pairS_pullS_cart (a : X ⟶ X') (b : Y ⟶ Y')
    (c : SFT.Cart u X Y) (c' : SFT.Cart u X' Y') (h : c.Comm c' a b)
    (p : F.obj X ⟶ G.obj Y) (q : F.obj X' ⟶ G.obj Y')
    (hp : F.map (c.iso (Y.cart u)).hom ≫ τ.app Y = p)
    (hq : F.map (c'.iso (Y'.cart u)).hom ≫ τ.app Y' = q)
    (w) (x) :
    pairS F R i a ((pairCart a b c c' h).pullS R i τ x) =
      relPullH R _ _ q.hom p.hom w i (pairS G R i b x) :=
  pairS_pullS R i τ a b c.hom c'.hom c.over c'.over h.eq p q
    (by rw [c.liftBC_eq]; exact hp) (by rw [c'.liftBC_eq]; exact hq) w x

end SinglePair

section Diagram

variable {J : Type*} [Category* J] {X : J ⥤ SFT S} {Y : J ⥤ SFT T} (M : Cell J)

lemma mapS_pullS_mapAlong (f : X ⟶ Y ⋙ baseChangeFunctor u)
    (d : X ⋙ F ⟶ Y ⋙ G)
    (h : ∀ j, F.map (f.app j) ≫ τ.app (Y.obj j) = d.app j) (x) :
    M.mapS X F R i ((M.mapAlong f).pullS R i τ x) =
      M.natS R i d (M.mapS Y G R i x) := by
  rw [mapS_apply, pullS_apply, Cx.square_H_apply (pull_mapAlong (P := via F R)
    (viaPull R τ) M f (viaPull R d) (fun j ↦ pull_triangle R (h j)))]
  rfl

lemma mapS_pullS_cartAlong (c : SFT.CartNat u X Y)
    (d : X ⋙ F ⟶ Y ⋙ G)
    (h : ∀ j, F.map ((c.app j).iso ((Y.obj j).cart u)).hom ≫ τ.app (Y.obj j) = d.app j) (x) :
    M.mapS X F R i ((M.cartAlong c).pullS R i τ x) =
      M.natS R i d (M.mapS Y G R i x) := by
  rw [mapS_apply, pullS_apply, Cx.square_H_apply (pull_cartAlong (P := via F R)
    (viaPull R τ) M c (viaPull R d) (fun j ↦ pull_triangle R (h j)))]
  rfl

end Diagram

variable (A) in
lemma pullS_toPost [IsSFT u] (d : F ⟶ SFT.postFunctor u ⋙ G)
    (h : ∀ X, F.map ((SFT.postUnit u).app X) ≫ τ.app ((SFT.postFunctor u).obj X) = d.app X)
    (x) :
    (A.toPost u).pullS R i τ x =
      A.natS R i d (A.mapS (SFT.postFunctor u) G R i x) := by
  rw [pullS_apply, pull_toPost (P := via F R) A (viaPull R τ) (viaPull R d)
    (fun X ↦ pull_triangle R (h X)), Cx.Hom.comp_H]
  rfl

end OAI.NumberTheory.Transcendence.Cell.Along
