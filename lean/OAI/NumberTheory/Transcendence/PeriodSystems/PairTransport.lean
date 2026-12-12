module

public import OAI.NumberTheory.Transcendence.Geo.Along.Ops

/-!
# Base change and factorization for maps of pairs

A morphism of pairs over a base map induces a map between their cellular
diagrams. Such maps compose over compositions of base maps. Cartesian
maps satisfy a unique factorization property over compatible triangles.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup (of)

universe u
namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Cell Cell.Along

variable {S T U : Scheme.{u}}
  {A : Cell (SFT S)} {B : Cell (SFT T)} {C : Cell (SFT U)}
  {X X' : SFT S} {Y Y' : SFT T} {Z Z' : SFT U}
  {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
  {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}

/-- Maps of pairs. -/
@[ext] structure PairMorphism (u : S ⟶ T) (a : X ⟶ X') (b : Y ⟶ Y') where
  left : X.X ⟶ Y.X
  right : X'.X ⟶ Y'.X
  overLeft : left ≫ Y.π = X.π ≫ u
  overRight : right ≫ Y'.π = X'.π ≫ u
  square : a.hom ≫ right = left ≫ b.hom

namespace PairMorphism

abbrev along (f : PairMorphism u a b) : Along (Cell.pair a) (Cell.pair b) u :=
  pair u a b f.left f.right f.overLeft f.overRight f.square

def Cartesian (f : PairMorphism u a b) : Prop :=
  IsPullback f.left X.π Y.π u ∧ IsPullback f.right X'.π Y'.π u

end PairMorphism

/-- Interpretation of `Along`.

* `.base` identifies Alongs with underlying chain maps supported on maps
  over the base map.
* The scheme and pair constructions agree with ordinary maps under
  this interpretation. There are cartesian base changes, satisfying
  unique lifting; including specifically schemes and pairs.
* In particular, given a triangle of base maps and compatible arrows
  over two of the sides, if the target side is cartesian one can
  choose the remaining arrow to commute. On schemes or pairs this
  works even on actual morphisms and commuting is verified also for
  the attached Alongs.
-/
structure BaseChangeCalculus (S T U : Scheme.{u}) : Prop where
  range {A : Cell (SFT S)} {B : Cell (SFT T)}
      (u : S ⟶ T) (m : A.bare ⟶ B.bare) :
    (∃ f : Along A B u, f.base = m) ↔
    ∀ i j, ∀ z ∈ (m.f i j).support, z ≫ (B.X j).π = (A.X i).π ≫ u
  inj {A : Cell (SFT S)} {B : Cell (SFT T)} (u : S ⟶ T) :
    Function.Injective (base : Along A B u → _)
  bc (B : Cell (SFT T)) (u : S ⟶ T) :
    (B.bc u).IsCart ∧ ∀ i, (B.bc u).base.Spot i i (of ((B.X i).cart u).hom)
  triangle {A : Cell (SFT S)} {B : Cell (SFT T)} {C : Cell (SFT U)}
      {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U} (e : u ≫ v = w)
      (g : Along B C v) (h : Along A C w) (hg : g.IsCart) :
    ∃! f : Along A B u, f.comp' g w e = h
  onSingle {X : SFT S} {Y : SFT T} {u : S ⟶ T}
      (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    (single u f hf).base.f () () = of f ∧
    (IsPullback f X.π Y.π u → (single u f hf).IsCart)
  triangleSingle {X : SFT S} {Y : SFT T} {Z : SFT U}
      {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U} (e : u ≫ v = w)
      (g : SFT.Cart v Y Z) (h : X.X ⟶ Z.X) (hh : h ≫ Z.π = X.π ≫ w) :
    ∃ (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u),
      f ≫ g.hom = h ∧
      (single u f hf).comp' (singleCart g) w e = single w h hh
  onPair {X X' : SFT S} {Y Y' : SFT T}
      {a : X ⟶ X'} {b : Y ⟶ Y'} {u : S ⟶ T}
      (f : PairMorphism u a b) :
    f.along.base.f (.inl ()) (.inl ()) = of f.left ∧
    f.along.base.f (.inr ()) (.inr ()) = of f.right ∧
    f.along.base.f (.inl ()) (.inr ()) = 0 ∧
    f.along.base.f (.inr ()) (.inl ()) = 0 ∧
    (f.Cartesian → f.along.IsCart)
  pairBase {Y Y' : SFT T} (b : Y ⟶ Y') (u : S ⟶ T) :
    ∃ f : PairMorphism u (b.baseChange u) b,
      f.left = (Y.cart u).hom ∧ f.right = (Y'.cart u).hom ∧ f.Cartesian
  pairComp {X X' : SFT S} {Y Y' : SFT T} {Z Z' : SFT U}
      {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
      {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U} (e : u ≫ v = w)
      (f : PairMorphism u a b) (g : PairMorphism v b c) :
    ∃ h : PairMorphism w a c,
      f.left ≫ g.left = h.left ∧ f.right ≫ g.right = h.right ∧
      f.along.comp' g.along w e = h.along
  trianglePair {X X' : SFT S} {Y Y' : SFT T} {Z Z' : SFT U}
      {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
      {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U} (e : u ≫ v = w)
      (g : PairMorphism v b c) (h : PairMorphism w a c) (hg : g.Cartesian) :
    ∃ f : PairMorphism u a b,
      f.left ≫ g.left = h.left ∧ f.right ≫ g.right = h.right ∧
      f.along.comp' g.along w e = h.along

private lemma triangleSingle (e : u ≫ v = w)
    {g : Y.X ⟶ Z.X} (pb : IsPullback g Y.π Z.π v)
    (h : X.X ⟶ Z.X) (hh : h ≫ Z.π = X.π ≫ w) :
    ∃ f : X.X ⟶ Y.X, f ≫ Y.π = X.π ≫ u ∧ f ≫ g = h :=
  ⟨pb.lift h (X.π ≫ u) (by rw [Category.assoc, e, hh]), pb.lift_snd .., pb.lift_fst ..⟩

private lemma pairComp (e : u ≫ v = w) (f : PairMorphism u a b) (g : PairMorphism v b c) :
    ∃ h : PairMorphism w a c,
      f.left ≫ g.left = h.left ∧ f.right ≫ g.right = h.right ∧
      f.along.comp' g.along w e = h.along := by
  refine ⟨⟨_,_,?_,?_,?_⟩, rfl, rfl, ?_⟩
  · rw [Category.assoc, g.overLeft, ← Category.assoc, f.overLeft, Category.assoc, e]
  · rw [Category.assoc, g.overRight, ← Category.assoc, f.overRight, Category.assoc, e]
  · rw [← Category.assoc, f.square, Category.assoc, g.square, Category.assoc]
  · simp only [PairMorphism.along, cone_comp', single_comp']

theorem baseChangeCalculus : BaseChangeCalculus S T U where
  range u m := ⟨by rintro ⟨f,rfl⟩; exact supported f, exists_base u m⟩
  inj _ := base_injective
  bc B u := ⟨B.isCart_bc u, bc_base_spot B u⟩
  triangle e _ h hg := ⟨hg.lift h _ e, hg.lift_comp' .., fun _ he =>
    hg.comp_injective _ e (he.trans (hg.lift_comp' ..).symm)⟩
  onSingle _ _ := ⟨single_base_f .., isCart_single _ _ _⟩
  triangleSingle e g h hh := by
    obtain ⟨f,hf,rfl⟩ := triangleSingle e g.pb h hh
    exact ⟨f,hf,rfl,single_comp' ..⟩
  onPair f := by
    refine ⟨?_,?_,cone_base_f_inl_inr ..,cone_base_f_inr_inl .., fun h =>
      isCart_pair _ _ _ _ _ _ _ _ h.1 h.2⟩
    · exact (cone_base_f_inl_inl ..).trans (single_base_f ..)
    · exact (cone_base_f_inr_inr ..).trans (single_base_f ..)
  pairBase {Y Y'} b u :=
    ⟨⟨_,_, (Y.cart u).over, (Y'.cart u).over, (SFT.comm_baseChange ..).eq⟩,
      rfl,rfl, (Y.cart u).pb, (Y'.cart u).pb⟩
  pairComp := pairComp
  trianglePair {X X' Y Y' Z Z' a b c u} _ _ e g h hg := by
    obtain ⟨f₁,o₁,E₁⟩ := triangleSingle e hg.1 _ h.overLeft
    obtain ⟨f₂,o₂,E₂⟩ := triangleSingle e hg.2 _ h.overRight
    have square : a.hom ≫ f₂ = f₁ ≫ b.hom := by
      apply hg.2.hom_ext
      · rw [Category.assoc, Category.assoc, E₂, h.square, g.square, ← E₁, Category.assoc]
      · simp [o₁,o₂]
    let f : PairMorphism u a b := ⟨_,_,o₁,o₂,square⟩
    refine ⟨f,E₁,E₂,?_⟩
    obtain ⟨z,e₁,e₂,E⟩ := pairComp e f g
    have : z = h := PairMorphism.ext (e₁.symm.trans E₁) (e₂.symm.trans E₂)
    rw [E,this]

end OAI.NumberTheory.Transcendence.PeriodSystems
