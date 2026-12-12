module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Products.Associator

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Basic
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Shuffle

/-!
# Shuffle pairing

* `SPair X Y Z`: bi-additive pairing of simplicial abelian groups.
  `p.pair` is its induced pairing on complexes, given explicitly by
  the shuffle recursion. We prove strict associativity, Koszul flip,
  and naturality.
* `Product X Y Z`: pointwise product of simplicial sets (allowing
  mixed universes). On chains, combine this with a coefficient
  pairing. The resulting pairing again has an explicit shuffle
  formula. Use `p.pair m`, or the shorthand `p.over R` in case of
  ring coefficients. Theorems `pair_single`, `pair_maps`, `pair_flip`,
  `pair_assoc`.
* `cross R X Y` external product into chains on the product simplicial
  set. `cross_assoc`, `cross_maps`, `cross_flip`.
* `barPair (F : C × D ⥤ E)`: pairing on bar complexes, with
  `barPair_vertex_left`, `barPair_point_left` etc for product with a point.
  `barCross C D` external product. With universes, `barPair` and `barCross`
  allow completely unrelated universes on C and D, while `barMap` expects
  source and target categories in matching universes.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SC

open CategoryTheory Simplicial Cx

variable {i j k : ℤ} {a b c n : ℕ}

section

variable (X : SimplicialObject AddCommGrpCat)

lemma map_map_op (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (x : X _⦋c⦌) :
    X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [op_comp, X.map_comp]; rfl

lemma d_place_zero (h : i+1=j) (hi : -((0:ℕ):ℤ)=i) (x : X _⦋0⦌) :
    (simpCx X).d h (place X hi x) = 0 :=
  (simpCx_isLE _ _ (by omega)).allEq _ _

variable {X}

/-- Reduce statements on chains to zero and a placed input. -/
@[elab_as_elim]
lemma place_cases {P : (simpCx X).E i → Prop} (z : (simpCx X).E i)
    (zero : P 0)
    (place : ∀ (a : ℕ) (hi : -(a:ℤ) = i) (x : X _⦋a⦌), P (place X hi x)) :
    P z := by
  rcases neg_nat_or_pos i with ⟨a,rfl⟩|hi
  · obtain ⟨x,rfl⟩ := (SC.place X rfl).surjective z
    apply place
  · rwa [(simpCx_isLE X i hi).allEq z 0]

end

@[ext]
structure SPair (X : SimplicialObject AddCommGrpCat)
    (Y : SimplicialObject AddCommGrpCat)
    (Z : SimplicialObject AddCommGrpCat) where
  app {u} : X.obj u →+ Y.obj u →+ Z.obj u
  natural {u v} (f : u ⟶ v) (x y) :
    Z.map f (app x y) = app (X.map f x) (Y.map f y)

universe u v w u' v' w'

namespace SPair

variable {X : SimplicialObject AddCommGrpCat.{u}}
  {Y : SimplicialObject AddCommGrpCat.{v}}
  {Z : SimplicialObject AddCommGrpCat.{w}} (p : SPair X Y Z)

def shuffle (h : a+b=n) : X _⦋a⦌ →+ Y _⦋b⦌ →+ Z _⦋n⦌ :=
  biAdd
    (fun x y => sh h fun α β => p.app (X.map α.op x) (Y.map β.op y))
    (fun _ _ _ => by simp [sh_add'])
    (fun _ _ _ => by simp [sh_add'])

lemma shuffle_apply (h : a+b=n) (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    p.shuffle h x y = sh h (fun α β => p.app (X.map α.op x) (Y.map β.op y)) := by
  rw [shuffle]; rfl

lemma shuffle_zero_left (x : X _⦋0⦌) (y : Y _⦋b⦌) :
    p.shuffle (Nat.zero_add b) x y = p.app (X.map (collapse b).op x) y := by
  rw [shuffle_apply, sh_zero_left, op_id, Y.map_id]; rfl

lemma shuffle_zero_right (x : X _⦋a⦌) (y : Y _⦋0⦌) :
    p.shuffle (Nat.add_zero a) x y = p.app x (Y.map (collapse a).op y) := by
  rw [shuffle_apply, sh_zero_right, op_id, X.map_id]; rfl

lemma boundary_shuffle (h : a+1+(b+1)=n+1)
    (x : X _⦋a+1⦌) (y : Y _⦋b+1⦌) :
    boundary Z (p.shuffle h x y) =
      p.shuffle (by omega) (boundary X x) y +
      sign ((a+1:ℕ):ℤ) • p.shuffle (by omega) x (boundary Y y) := by
  simp only [shuffle_apply, map_sh]
  simp only [boundary_apply, SimplicialObject.δ, map_sum, map_zsmul,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, natural, map_map_op]
  exact sh_boundary h (fun α β => p.app (X.map α.op x) (Y.map β.op y))

lemma boundary_shuffle_left (x : X _⦋0⦌) (y : Y _⦋b+1⦌) :
    boundary Z (p.shuffle (Nat.zero_add _) x y) = p.shuffle (Nat.zero_add _) x (boundary Y y) := by
  simp only [shuffle_zero_left, boundary_apply, SimplicialObject.δ, map_sum, map_zsmul,
    natural, map_map_op, comp_collapse]

lemma boundary_shuffle_right (x : X _⦋a+1⦌) (y : Y _⦋0⦌) :
    boundary Z (p.shuffle (Nat.add_zero _) x y) = p.shuffle (Nat.add_zero _) (boundary X x) y := by
  simp only [shuffle_zero_right, boundary_apply, SimplicialObject.δ, map_sum, map_zsmul,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, natural, map_map_op, comp_collapse]

private def graded (h : i+j=k) :
    (simpCx X).E i →+ (simpCx Y).E j →+ (simpCx Z).E k :=
  placeDesc X fun {a} hi =>
    (placeDesc Y fun {b} hj =>
      ((p.shuffle (a:=a) (b:=b) rfl).compr₂
        (place Z (by omega)).toAddMonoidHom).flip).flip

private lemma graded_place (h : i+j=k) (hi : -(a:ℤ)=i) (hj : -(b:ℤ)=j)
    (hn : a+b=n) (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    p.graded h (place X hi x) (place Y hj y) =
      place Z (by omega) (p.shuffle hn x y) := by
  subst n
  rw [graded, placeDesc_place, AddMonoidHom.flip_apply, placeDesc_place]
  rfl

/-- Shuffle pairing on complexes. -/
def pair : Pairing (simpCx X) (simpCx Y) (simpCx Z) where
  f := p.graded
  leibniz h hi hj hk x y := by
    cases x using place_cases
    · simp
    rename_i a ha x
    cases y using place_cases
    · simp
    rename_i b hb y
    cases a <;> cases b
    · rw [graded_place _ _ _ _ rfl, d_place_zero, d_place_zero, d_place_zero]; simp
    · rw [graded_place _ _ _ _ (Nat.zero_add _), d_place, d_place_zero, d_place,
          boundary_shuffle_left, graded_place _ _ _ _ (Nat.zero_add _)]
      simp [← ha]
    · rw [graded_place _ _ _ _ (Nat.add_zero _), d_place, d_place_zero, d_place,
          boundary_shuffle_right, graded_place _ _ _ _ (Nat.add_zero _)]
      simp
    · rw [graded_place _ _ _ _ (Nat.add_succ _ _), d_place, d_place, d_place,
          boundary_shuffle, map_add, map_zsmul]
      rw [graded_place _ _ _ _ (show _ = _ from (Nat.add_succ _ _).trans (Nat.succ_add _ _).symm),
          graded_place _ _ _ _ rfl]
      simp only [← ha, sign_neg]

lemma pair_place (h : i+j=k) (hi : -(a:ℤ)=i) (hj : -(b:ℤ)=j)
    (hn : a+b=n) (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    p.pair.f h (place X hi x) (place Y hj y) =
      place Z (by omega) (p.shuffle hn x y) :=
  p.graded_place h hi hj hn x y

@[expose]
def flip : SPair Y X Z where
  app := p.app.flip
  natural _ _ _ := p.natural ..

lemma pair_flip : p.flip.pair = p.pair.flip := by
  ext i j k h y x
  cases y using place_cases
  · simp
  rename_i b hb y
  cases x using place_cases
  · simp
  rename_i a ha x
  subst i; subst j
  rw [Pairing.flip_f_apply, pair_place _ _ _ _ (Nat.add_comm b a),
    pair_place _ _ _ _ rfl, neg_mul_neg, mul_comm (b:ℤ), ← map_zsmul, shuffle_apply, shuffle_apply]
  rw [← sh_flip]; rfl

variable {X₂ : SimplicialObject AddCommGrpCat.{u'}}
  {Y₂ : SimplicialObject AddCommGrpCat.{v'}}
  {Z₂ : SimplicialObject AddCommGrpCat.{w'}}

/-- Pointwise generalized associativity descends to shuffle. -/
lemma pair_assoc (q : SPair Z X₂ Z₂) (r : SPair Y X₂ Y₂) (s : SPair X Y₂ Z₂)
    (h : ∀ u (x : X.obj u) y z, q.app (p.app x y) z = s.app x (r.app y z)) :
    p.pair.Assoc q.pair r.pair s.pair := by
  intro i j k ij jk n hij hjk hn x y z
  cases x using place_cases
  · simp
  rename_i a ha x
  cases y using place_cases
  · simp
  rename_i b hb y
  cases z using place_cases
  · simp
  rename_i c hc z
  rw [p.pair_place _ _ _ rfl, r.pair_place _ _ _ rfl, q.pair_place _ _ _ (Nat.add_assoc a b c),
    s.pair_place _ _ _ rfl]
  congr 1
  rw [p.shuffle_apply, r.shuffle_apply, map_sh (s.shuffle _ x),
    ← AddMonoidHom.flip_apply (q.shuffle _) _ z, map_sh]
  simp only [AddMonoidHom.flip_apply, shuffle_apply, p.natural, r.natural, map_map_op, h]
  exact sh_assoc rfl (Nat.add_assoc _ _ _) rfl rfl
    (fun α β γ => s.app (X.map α.op x) (r.app (Y.map β.op y) (X₂.map γ.op z)))

lemma pair_maps {X' Y' Z'} (q : SPair X' Y' Z')
    (f : X ⟶ X') (g : Y ⟶ Y') (l : Z ⟶ Z')
    (h : ∀ u x y, l.app u (p.app x y) = q.app (f.app u x) (g.app u y)) :
    p.pair.Maps q.pair (simpMap f) (simpMap g) (simpMap l) := by
  intro i j k e x y
  cases x using place_cases
  · simp
  cases y using place_cases
  · simp
  rw [p.pair_place _ _ _ rfl, simpMap_place, simpMap_place, simpMap_place, q.pair_place _ _ _ rfl]
  simp only [shuffle_apply, map_sh, h, NatTrans.naturality_apply]

lemma pair_left (R : Type*) [Ring R] [SAScalar X R] [SAScalar Z R]
    (h : ∀ u (r : R) (x : X.obj u) y, p.app (r • x) y = r • p.app x y) :
    p.pair.LeftLinear R := by
  intro i j k e r x y
  cases x using place_cases
  · simp
  cases y using place_cases
  · simp
  rw [← place_smul, pair_place _ _ _ _ rfl, pair_place _ _ _ _ rfl,
    ← place_smul, shuffle_apply, shuffle_apply]
  congr 1
  simp only [SAScalar.map_smul, h]
  exact (map_sh (DistribSMul.toAddMonoidHom _ r) _ _).symm

lemma pair_right (R : Type*) [Ring R] [SAScalar Y R] [SAScalar Z R]
    (h : ∀ u (r : R) (x : X.obj u) y, p.app x (r • y) = r • p.app x y) :
    p.pair.RightLinear R := by
  rw [← Pairing.flip_flip p.pair, ← pair_flip]
  exact (p.flip.pair_left R (fun u r y x => h u r x y)).flip

end SPair

@[ext]
structure Product (X : SSet) (Y : SSet) (Z : SSet) where
  app {u} : X.obj u → Y.obj u → Z.obj u
  natural {u v} (f : u ⟶ v) (x y) :
    Z.map f (app x y) = app (X.map f x) (Y.map f y)

namespace Product

variable {X : SSet.{u}} {Y : SSet.{v}} {Z : SSet.{w}}
  {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (p : Product X Y Z) (m : A →+ B →+ C) {l : SimplexCategoryᵒᵖ}

private def bi : (free A X).obj l →+ (free B Y).obj l →+ (free C Z).obj l :=
  atomDesc X fun x =>
    (atomDesc Y fun y => (m.compr₂ (atom Z (p.app x y))).flip).flip

private lemma bi_atom (x : X.obj l) (y : Y.obj l) (r : A) (s : B) :
    p.bi m (atom X x r) (atom Y y s) = atom Z (p.app x y) (m r s) := by
  rw [bi, atomDesc_atom, AddMonoidHom.flip_apply, atomDesc_atom]; rfl

def lift : SPair (free A X) (free B Y) (free C Z) where
  app := bi p m
  natural f c d := by
    induction c using free_induction with
    | zero => simp
    | add _ _ h h' => simp [h,h']
    | atom =>
      induction d using free_induction with
      | zero => simp
      | add _ _ h h' => simp [h,h']
      | atom => rw [bi_atom, map_atom, natural, map_atom, map_atom, bi_atom]

@[simp] lemma lift_atom (x : X.obj l) (y : Y.obj l) (r : A) (s : B) :
    (p.lift m).app (atom X x r) (atom Y y s) = atom Z (p.app x y) (m r s) :=
  bi_atom ..

/-- Product on chains, using the given coefficient pairing. -/
@[expose]
def pair : Pairing (chain A X) (chain B Y) (chain C Z) :=
  (p.lift m).pair

lemma pair_single (h : i+j=k) (hi : -(a:ℤ)=i) (hj : -(b:ℤ)=j)
    (hn : a+b=n) (x : X _⦋a⦌) (y : Y _⦋b⦌) (r : A) (s : B) :
    (p.pair m).f h (single X hi x r) (single Y hj y s) =
      sh hn (fun α β =>
        single Z (by omega) (p.app (X.map α.op x) (Y.map β.op y)) (m r s)) := by
  rw [← place_atom, ← place_atom, pair, SPair.pair_place _ _ _ _ hn,
      SPair.shuffle_apply, map_sh]
  simp

lemma pair_maps {X' Y' Z'} (q : Product X' Y' Z') (f : X ⟶ X') (g : Y ⟶ Y') (l : Z ⟶ Z')
    (h : ∀ u x y, l.app u (p.app x y) = q.app (f.app u x) (g.app u y)) :
    (p.pair m).Maps (q.pair m) (chainMap A f) (chainMap B g) (chainMap C l) :=
  (p.lift m).pair_maps _ _ _ _ fun u c d => by
    induction c using free_induction with
    | zero => simp
    | add _ _ h h' => simp [h,h']
    | atom =>
      induction d using free_induction with
      | zero => simp
      | add _ _ h h' => simp [h,h']
      | atom => simp [h]

variable {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']

lemma pair_coeff (n : A' →+ B' →+ C') (f : A →+ A') (g : B →+ B') (l : C →+ C')
    (h : ∀ r s, l (m r s) = n (f r) (g s)) :
    (p.pair m).Maps (p.pair n) (chainCoeff X f) (chainCoeff Y g) (chainCoeff Z l) := by
  intro i j k e c d
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single =>
    induction d using chain_induction with
    | zero => simp
    | add _ _ h h' => simp [h,h']
    | single =>
      rw [chainCoeff_single, chainCoeff_single, pair_single _ _ _ _ _ rfl,
        pair_single _ _ _ _ _ rfl, map_sh]
      simp only [chainCoeff_single, h]

@[expose]
def flip : Product Y X Z where
  app y x := p.app x y
  natural _ _ _ := p.natural ..

lemma pair_flip :
    p.flip.pair m.flip = (p.pair m).flip := by
  have e : p.flip.lift m.flip = (p.lift m).flip := by
    ext u d c
    induction c using free_induction with
    | zero => simp
    | add _ _ h h' => simp [h,h']
    | atom =>
      induction d using free_induction with
      | zero => simp
      | add _ _ h h' => simp [h,h']
      | atom => simp [SPair.flip, flip]
  rw [pair, e, SPair.pair_flip]; rfl

lemma pair_assoc {X' : SSet} {Y' : SSet} {Z' : SSet}
    (q : Product Z X' Z') (r : Product Y X' Y') (s : Product X Y' Z')
    (m₂ : C →+ A' →+ C') (m₃ : B →+ A' →+ B') (m₄ : A →+ B' →+ C')
    (h : ∀ u (x : X.obj u) y z, q.app (p.app x y) z = s.app x (r.app y z))
    (hm : ∀ a b c, m₂ (m a b) c = m₄ a (m₃ b c)) :
    (p.pair m).Assoc (q.pair m₂) (r.pair m₃) (s.pair m₄) :=
  (p.lift m).pair_assoc _ _ _ fun u x y z => by
    induction x using free_induction with
    | zero => simp
    | add _ _ h h' => simp [h,h']
    | atom =>
      induction y using free_induction with
      | zero => simp
      | add _ _ h h' => simp [h,h']
      | atom =>
        induction z using free_induction with
        | zero => simp
        | add _ _ h h' => simp only [map_add,h,h']
        | atom => simp [h, hm]

lemma pair_left (R : Type*) [Ring R] [Module R A] [Module R C]
    (h : ∀ (t : R) x y, m (t • x) y = t • m x y) :
    (p.pair m).LeftLinear R :=
  (p.lift m).pair_left R fun u t x y => by
    induction x using free_induction with
    | zero => simp
    | add _ _ h h' => simp [smul_add,h,h']
    | atom =>
      induction y using free_induction with
      | zero => simp
      | add _ _ h h' => simp [smul_add,h,h']
      | atom => rw [← atom_smul, lift_atom, lift_atom, h, atom_smul]

lemma pair_right (R : Type*) [Ring R] [Module R B] [Module R C]
    (h : ∀ (t : R) x y, m x (t • y) = t • m x y) :
    (p.pair m).RightLinear R := by
  rw [← Pairing.flip_flip (p.pair m), ← pair_flip]
  exact (p.flip.pair_left m.flip R (fun t y x => h t x y)).flip

lemma pair_vertex_left {Z : SSet.{v}} (p : Product X Y Z)
    (x : X _⦋0⦌) (r : A) (f : Y ⟶ Z)
    (h : ∀ n (y : Y _⦋n⦌), p.app (X.map (collapse n).op x) y = f.app _ y)
    (m : A →+ B →+ B) (hm : ∀ b, m r b = b)
    (c : (chain B Y).E i) :
    (p.pair m).f (zero_add i) (single X (by decide) x r) c = (chainMap B f).f i c := by
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single =>
    rw [pair_single _ _ _ _ _ (Nat.zero_add _), sh_zero_left, op_id, Y.map_id, hm, h,
      chainMap_single]
    rfl

lemma pair_vertex_right {Z : SSet.{u}} (p : Product X Y Z)
    (y : Y _⦋0⦌) (s : B) (f : X ⟶ Z)
    (h : ∀ n (x : X _⦋n⦌), p.app x (Y.map (collapse n).op y) = f.app _ x)
    (m : A →+ B →+ A) (hm : ∀ a, m a s = a)
    (c : (chain A X).E i) :
    (p.pair m).f (add_zero i) c (single Y (by decide) y s) = (chainMap A f).f i c := by
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single =>
    rw [pair_single _ _ _ _ _ (Nat.add_zero _), sh_zero_right, op_id, X.map_id, hm, h,
      chainMap_single]
    rfl

@[expose]
def post {Z'} (l : Z ⟶ Z') : Product X Y Z' where
  app x y := l.app _ (p.app x y)
  natural _ _ _ := by rw [← l.naturality_apply, natural]

@[expose]
def pre {X' Y'} (f : X' ⟶ X) (g : Y' ⟶ Y) : Product X' Y' Z where
  app x y := p.app (f.app _ x) (g.app _ y)
  natural _ _ _ := by rw [natural, f.naturality_apply, g.naturality_apply]

lemma pair_post {Z'} (l : Z ⟶ Z') :
    (p.post l).pair m = (p.pair m).post (chainMap C l) := by
  have h := p.pair_maps m (p.post l) (𝟙 _) (𝟙 _) l (fun _ _ _ => rfl)
  rw [chainMap_id, chainMap_id] at h
  ext
  exact (h _ _ _).symm

lemma pair_pre {X' Y'} (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (p.pre f g).pair m = (p.pair m).pre (chainMap A f) (chainMap B g) := by
  have h := (p.pre f g).pair_maps m p f g (𝟙 _) (fun _ _ _ => rfl)
  rw [chainMap_id] at h
  ext
  exact h _ _ _

variable (R : Type*) [CommRing R]

/-- Shuffle product with coefficients in R. -/
abbrev over : Pairing (chain R X) (chain R Y) (chain R Z) :=
  p.pair AddMonoidHom.mul

lemma over_flip : p.flip.over R = (p.over R).flip := by
  unfold over
  rw [← pair_flip]
  congr 1
  ext r s
  exact mul_comm r s

lemma over_bilinear : (p.over R).Bilinear R :=
  ⟨p.pair_left _ _ (fun _ _ _ => mul_assoc ..),
    p.pair_right _ _ (fun _ _ _ => mul_left_comm ..)⟩

lemma over_assoc {X' : SSet} {Y' : SSet} {Z' : SSet}
    (q : Product Z X' Z') (r : Product Y X' Y') (s : Product X Y' Z')
    (h : ∀ u (x : X.obj u) y z, q.app (p.app x y) z = s.app x (r.app y z)) :
    (p.over R).Assoc (q.over R) (r.over R) (s.over R) :=
  p.pair_assoc _ _ _ _ _ _ _ h mul_assoc

end Product

section Tensor
open MonoidalCategory

variable (X Y : SSet.{u})

@[expose]
def couple : Product X Y (X ⊗ Y) where
  app x y := (x, y)
  natural _ _ _ := rfl

variable {X Y} {Z : SSet.{u}}

/-- Curry in reverse: product as a morphism out of a tensor. -/
@[expose]
def Product.toMap (p : Product X Y Z) : X ⊗ Y ⟶ Z where
  app _ := ↾fun z => p.app z.1 z.2
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z => (p.natural f z.1 z.2).symm

@[simp]
lemma couple_post (p : Product X Y Z) : (couple X Y).post p.toMap = p :=
  rfl

variable (R : Type*) [CommRing R]

/-- External product on chains. -/
abbrev cross (X Y : SSet.{u}) : Pairing (chain R X) (chain R Y) (chain R (X ⊗ Y)) :=
  (couple X Y).over R

lemma Product.over_toMap (p : Product X Y Z) :
    p.over R = (cross R X Y).post (chainMap R p.toMap) :=
  (couple X Y).pair_post _ p.toMap

lemma cross_maps {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (cross R X Y).Maps (cross R X' Y') (chainMap R f) (chainMap R g) (chainMap R (f ⊗ₘ g)) :=
  (couple X Y).pair_maps _ _ _ _ _ (fun _ _ _ => rfl)

variable (X Y Z)

lemma cross_assoc :
    (cross R X Y).Assoc
      ((cross R (X ⊗ Y) Z).post (chainMap R (α_ X Y Z).hom))
      (cross R Y Z) (cross R X (Y ⊗ Z)) := by
  unfold cross Product.over
  rw [← Product.pair_post]
  exact Product.over_assoc _ R _ _ _ fun _ _ _ _ => rfl

lemma cross_flip :
    (cross R X Y).flip = (cross R Y X).post (chainMap R (β_ Y X).hom) :=
  ((couple X Y).over_flip R).symm.trans ((couple Y X).pair_post _ (β_ Y X).hom)

end Tensor

section Bar

variable {C : Type u} [Category.{u'} C] {D : Type v} [Category.{v'} D]
  {E : Type w} [Category.{w'} E]

/-- A bifunctor gives a product on nerves. -/
@[expose]
def nerveProduct (F : C × D ⥤ E) : Product (nerve C) (nerve D) (nerve E) where
  app x y := (Functor.prod' x y) ⋙ F
  natural _ _ _ := rfl

/-- Bar pairing from a bifunctor, also for mixed universes. -/
@[expose]
def barPair (F : C × D ⥤ E) : Pairing (bar C) (bar D) (bar E) :=
  (nerveProduct F).over ℚ

/-- External bar pairing. -/
abbrev barCross (C : Type*) [Category* C] (D : Type*) [Category* D] :=
  barPair (𝟭 (C × D))

variable {C' : Type u} [Category.{u'} C']
  {D' : Type v} [Category.{v'} D']
  {E' : Type w} [Category.{w'} E']

lemma barPair_maps (F : C × D ⥤ E) (G : C' × D' ⥤ E')
    (f : C ⥤ C') (g : D ⥤ D') (l : E ⥤ E')
    (h : F ⋙ l = f.prod g ⋙ G) :
    (barPair F).Maps (barPair G) (barMap f) (barMap g) (barMap l) :=
  (nerveProduct F).pair_maps _ _ _ _ _ fun _ x y =>
    congrArg (fun K => (nerveProduct K).app x y) h

lemma barPair_post (F : C × D ⥤ E) (l : E ⥤ E') :
    barPair (F ⋙ l) = (barPair F).post (barMap l) :=
  (nerveProduct F).pair_post _ (nerveMap l)

lemma barPair_pre (G : C' × D' ⥤ E) (f : C ⥤ C') (g : D ⥤ D') :
    barPair (f.prod g ⋙ G) = (barPair G).pre (barMap f) (barMap g) :=
  (nerveProduct G).pair_pre _ (nerveMap f) (nerveMap g)

lemma barCross_maps (f : C ⥤ C') (g : D ⥤ D') :
    (barCross C D).Maps (barCross C' D') (barMap f) (barMap g) (barMap (f.prod g)) :=
  barPair_maps _ _ _ _ _ (by rfl)

lemma barPair_flip (F : C × D ⥤ E) :
    (barPair F).flip = barPair (CategoryTheory.Prod.swap D C ⋙ F) :=
  ((nerveProduct F).over_flip ℚ).symm

lemma barPair_assoc {J : Type*} [Category* J] {L : Type*} [Category* L] {M : Type*} [Category* M]
    (F : C × D ⥤ E) (G : E × J ⥤ M) (F' : D × J ⥤ L) (G' : C × L ⥤ M)
    (h : F.prod (𝟭 J) ⋙ G = prod.associator C D J ⋙ (𝟭 C).prod F' ⋙ G') :
    (barPair F).Assoc (barPair G) (barPair F') (barPair G') :=
  (nerveProduct F).over_assoc ℚ _ _ _ fun _ x y z =>
    congrArg (fun K => (nerveProduct K).app ((nerveProduct (𝟭 _)).app x y) z) h

lemma barCross_assoc :
    (barCross C D).Assoc
      ((barCross (C × D) E).post (barMap (prod.associator C D E)))
      (barCross D E) (barCross C (D × E)) := by
  unfold barCross
  rw [← barPair_post]
  exact barPair_assoc _ _ _ _ (by rfl)

lemma barPair_vertex_left (F : C × D ⥤ D') (x : C) (c : (bar D).E i) :
    (barPair F).f (zero_add i) (vertex x) c =
      (barMap (CategoryTheory.Prod.sectR x D ⋙ F)).f i c :=
  (nerveProduct F).pair_vertex_left _
    (1 : ℚ) (nerveMap _) (fun _ _ => by rfl) AddMonoidHom.mul one_mul c

lemma barPair_vertex_right (F : C × D ⥤ C') (c : (bar C).E i) (y : D) :
    (barPair F).f (add_zero i) c (vertex y) =
      (barMap (CategoryTheory.Prod.sectL C y ⋙ F)).f i c :=
  (nerveProduct F).pair_vertex_right _
    (1 : ℚ) (nerveMap _) (fun _ _ => by rfl) AddMonoidHom.mul mul_one c

lemma barPair_point_left (F : C × D ⥤ D') (x : C) (c : (bar D).H i) :
    (barPair F).H (zero_add i) (point x) c =
      (barMap (CategoryTheory.Prod.sectR x D ⋙ F)).H i c := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj c
  rw [point, Pairing.H_cl _ _ (cycle_vertex _) hc, Hom.H_cl _ hc, barPair_vertex_left]

lemma barPair_point_right (F : C × D ⥤ C') (c : (bar C).H i) (y : D) :
    (barPair F).H (add_zero i) c (point y) =
      (barMap (CategoryTheory.Prod.sectL C y ⋙ F)).H i c := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj c
  rw [point, Pairing.H_cl _ _ hc (cycle_vertex _), Hom.H_cl _ hc, barPair_vertex_right]

end Bar

section

open MonoidalCategory
variable (C D : Type u) [Category.{v} C] [Category.{v} D]

@[expose]
def nerveTensor : nerve C ⊗ nerve D ≅ nerve (C × D) where
  hom := (nerveProduct (𝟭 _)).toMap
  inv := CartesianMonoidalCategory.lift
    (nerveMap (CategoryTheory.Prod.fst _ _)) (nerveMap (CategoryTheory.Prod.snd _ _))
  hom_inv_id := by rfl
  inv_hom_id := by rfl

lemma barCross_toMap :
    barCross C D = (cross ℚ (nerve C) (nerve D)).post (chainsMap (nerveTensor C D).hom) :=
  (nerveProduct (𝟭 _)).over_toMap ℚ

end

end OAI.NumberTheory.Transcendence.SC
