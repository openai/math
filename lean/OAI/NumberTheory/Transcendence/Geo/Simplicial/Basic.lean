module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Field.Rat
public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing

/-!
# Simplicial chains

* `Cx.ofChain`: view an abelian chain complex over ℕ as a cochain complex.
* `SC.simpCx`: alternating face map complex as Cx. The n-th group goes in
  degree -n, via `place X h`, with `h : -(n:ℤ) = i` (often `rfl`).
* `chain A X` for a simplicial set, with abelian coefficients A.
  Free on simplices (unnormalized). `single`, `chainDesc`, `chainMap`.
* `chains`: shorthand for rational chains.
* `bar C`: rational chains on the nerve of a category.

For degree constraints prefer `by decide` over `rfl` if integer expressions
are not syntactically identical. `simp only` helps avoid index normalization.
`chain_ext` and `chain_induction` reduce to generators `single`.
-/

public section
noncomputable section

open CategoryTheory

universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable (X : ChainComplex AddCommGrpCat.{u} ℕ) {i j : ℤ} {n : ℕ}

/- Reindex via Π. Use opacity to limit defeq cost. -/

namespace OfChainAux

def Raw (i : ℤ) : AddCommGrpCat :=
  AddCommGrpCat.of (∀ n : { n : ℕ // -(n:ℤ) = i }, X.X n.val)

def act (f : ∀ n, X.X n → X.X n) (x : Raw X i) : Raw X i :=
  fun n => f n.val (x n)

theorem act_int (z : ℤ) (x : Raw X i) : act X (fun _ => (z • ·)) x = z • x := by
  funext; rfl

@[expose, implicit_reducible]
def Spot (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (Raw X i) (HCore.reset _ (act_int X))

def d (h : i + 1 = j) : Spot X i →+ Spot X j where
  toFun x n := X.d (n.val+1) n.val (x ⟨_, by have := n.2; omega⟩)
  map_zero' := funext fun n => map_zero _
  map_add' x y := funext fun n => map_add _ _ _

lemma dd {k : ℤ} (h : i+1=j) (g : j+1=k) (x : Spot X i) :
    d X g (d X h x) = 0 := by
  funext n
  exact ConcreteCategory.congr_hom (X.d_comp_d (n.val+1+1) (n.val+1) n.val)
    (x ⟨_, by have := n.prop; omega⟩)

end OfChainAux

open OfChainAux

/-- Non-negative chain complex as Cx (in non-positive degrees). -/
@[expose, implicit_reducible]
def ofChain : Cx where
  E := Spot X
  d := OfChainAux.d X
  d_d := OfChainAux.dd X

lemma ofChain_isLE : (ofChain X).IsLE 0 := fun _ h => ⟨by
  intro x y; funext n; have := n.2; omega⟩

def ofChainPut (hi : -(n:ℤ) = i) : X.X n ≃+ (ofChain X).E i := by
  letI : Unique { m : ℕ // -(m:ℤ) = i } := {
    default := ⟨n, hi⟩
    uniq := fun m => Subtype.ext (show m.val = n by have := m.prop; omega) }
  exact (AddEquiv.piUnique (fun m : { m : ℕ // -(m:ℤ) = i } => X.X m.val)).symm

lemma ofChain_d_put (h : i+1=j) (hi : -((n+1:ℕ):ℤ) = i) (x : X.X (n+1)) :
    (ofChain X).d h (ofChainPut X hi x) =
      ofChainPut X (by omega) (X.d (n+1) n x) := by
  apply (ofChainPut X (n := n) (by omega)).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change X.d (n+1) n ((ofChainPut X hi).symm ((ofChainPut X hi) x)) = _
  rw [AddEquiv.symm_apply_apply]

section
variable (R : Type*) [Ring R] [∀ n, Module R (X.X n)]

@[expose, implicit_reducible]
def ofChainModule (i : ℤ) : Module R ((ofChain X).E i) where
  smul r := act X (fun _ => (r • ·))
  smul_zero r := by funext n; exact smul_zero r
  smul_add r x y := by funext n; exact smul_add r (x n) (y n)
  one_smul x := by funext n; exact one_smul R (x n)
  mul_smul r s x := by funext n; exact mul_smul r s (x n)
  add_smul r s x := by funext n; exact add_smul r s (x n)
  zero_smul x := by funext n; exact zero_smul R (x n)

attribute [local instance] ofChainModule

lemma ofChainPut_smul (hi : -(n:ℤ) = i) (r : R) (x : X.X n) :
    ofChainPut X hi (r • x) = r • ofChainPut X hi x := by
  apply (ofChainPut X hi).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change _ = r • (ofChainPut X hi).symm (ofChainPut X hi x)
  rw [AddEquiv.symm_apply_apply]

@[expose, implicit_reducible]
def ofChainScalar (comm : ∀ n (r : R) (x : X.X (n+1)),
    X.d _ n (r • x) = r • X.d _ n x) : (ofChain X).Scalar R where
  d_smul h r x := by funext n; exact comm _ r _

end

def ofChainAt {A : Type*} [AddCommGroup A]
    (f : ∀ {n : ℕ}, -(n:ℤ) = i → (X.X n →+ A)) :
    (ofChain X).E i →+ A :=
  if h : i ≤ 0 then
    (f (n := (-i).toNat) (by omega)).comp (ofChainPut X (by omega)).symm.toAddMonoidHom
  else 0

@[simp]
lemma ofChainAt_put {A : Type*} [AddCommGroup A]
    (f : ∀ {n : ℕ}, -(n:ℤ) = i → (X.X n →+ A))
    (hi : -(n:ℤ) = i) (x : X.X n) :
    ofChainAt X f (ofChainPut X hi x) = f hi x := by
  obtain rfl : n = (-i).toNat := by omega
  rw [ofChainAt, dite_eq_left (by omega)]
  simp

lemma neg_nat_or_pos (i : ℤ) : (∃ n : ℕ, -(n:ℤ) = i) ∨ 0 < i := by
  rcases le_or_gt i 0 with h|h
  · exact .inl ⟨(-i).toNat, by omega⟩
  · exact .inr h

lemma ofChain_ext {Z : Cx} {f g : ofChain X ⟶ₖ Z}
    (h : ∀ (n : ℕ) (x : X.X n),
      f.f _ (ofChainPut X rfl x) = g.f _ (ofChainPut X rfl x)) : f = g := by
  ext k a
  rcases neg_nat_or_pos k with ⟨n,rfl⟩|hk
  · obtain ⟨x,rfl⟩ := (ofChainPut X rfl).surjective a
    exact h _ _
  · have := ofChain_isLE X _ hk; rw [Subsingleton.elim a 0]; simp

section
variable {Z : Cx}
  (f : ∀ {n : ℕ} {i : ℤ}, -(n:ℤ) = i → (X.X n →+ Z.E i))

def ofChainDesc
    (zero : ∀ x : X.X 0, Z.d rfl (f rfl x) = 0)
    (succ : ∀ n (x : X.X (n+1)), Z.d (by omega) (f rfl x) = f rfl (X.d _ n x)) :
    ofChain X ⟶ₖ Z where
  f _ := ofChainAt X f
  comm {k l} h a := by
    rcases neg_nat_or_pos k with ⟨n,rfl⟩|hk
    · obtain ⟨x,rfl⟩ := (ofChainPut X rfl).surjective a
      rw [ofChainAt_put]
      cases n with
      | zero =>
        subst l
        rw [zero]
        have := ofChain_isLE X (-((0 : ℕ):ℤ)+1) (by decide)
        rw [Subsingleton.elim ((ofChain X).d _ _) 0, map_zero]
      | succ n =>
        obtain rfl : -(n:ℤ) = l := by omega
        rw [ofChain_d_put, ofChainAt_put]
        exact succ n x
    · have := ofChain_isLE X _ hk
      rw [Subsingleton.elim a 0]
      simp

@[simp]
lemma ofChainDesc_put (zero succ)
    (hi : -(n:ℤ) = i) (x : X.X n) :
    (ofChainDesc X f zero succ).f _ (ofChainPut X hi x) = f hi x :=
  ofChainAt_put _ _ _ _

end

variable {X} {Y Z : ChainComplex AddCommGrpCat.{u} ℕ}

def ofChainMap (f : X ⟶ Y) : ofChain X ⟶ₖ ofChain Y :=
  ofChainDesc _ (fun h => (ofChainPut _ h).toAddMonoidHom.comp (f.f _).hom)
    (fun _ => (ofChain_isLE _ _ (by decide)).allEq _ _)
    (fun n x => by
      change (ofChain Y).d _ (ofChainPut _ rfl _) = ofChainPut _ rfl _
      rw [ofChain_d_put]
      exact congrArg _ (ConcreteCategory.congr_hom (f.comm _ n) x))

@[simp]
lemma ofChainMap_put (f : X ⟶ Y) (hi : -(n:ℤ) = i) (x : X.X n) :
    (ofChainMap f).f _ (ofChainPut X hi x) =
      ofChainPut Y hi (f.f n x) := by
  rw [ofChainMap, ofChainDesc_put]; rfl

@[simp] lemma ofChainMap_id : ofChainMap (𝟙 X) = Hom.id _ :=
  ofChain_ext X fun n x => by rw [ofChainMap_put]; rfl

lemma ofChainMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofChainMap (f ≫ g) = (ofChainMap g).comp (ofChainMap f) :=
  ofChain_ext X fun n x => by simp

@[expose] def ofChainFunctor : ChainComplex AddCommGrpCat ℕ ⥤ Cx where
  obj := ofChain
  map := ofChainMap
  map_id _ := ofChainMap_id
  map_comp := ofChainMap_comp

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.NumberTheory.Transcendence.SC
open AlgebraicTopology Cx Simplicial

section Simplicial

variable (X : SimplicialObject AddCommGrpCat.{u})
  {i j : ℤ} {n : ℕ}

/-- Alternating face map complex (wrapper resetting term definition). -/
@[expose, implicit_reducible]
def alt : ChainComplex AddCommGrpCat ℕ :=
  { (alternatingFaceMapComplex _).obj X with X := fun n => X _⦋n⦌ }

/-- Simplicial abelian group gives a complex. -/
@[expose, implicit_reducible]
def simpCx : Cx := ofChain (alt X)

lemma simpCx_isLE : (simpCx X).IsLE 0 := ofChain_isLE _

/-- Place the n-th group in degree -n. -/
@[expose]
def place (hi : -(n:ℤ) = i) : X _⦋n⦌ ≃+ (simpCx X).E i :=
  ofChainPut (alt X) hi

@[expose]
def boundary : X _⦋n+1⦌ →+ X _⦋n⦌ := ((alt X).d _ _).hom

lemma boundary_apply (x : X _⦋n+1⦌) :
    boundary X x = ∑ k : Fin (n+2), sign k.val • X.δ k x := by
  change AddCommGrpCat.homAddEquiv (M := X _⦋n+1⦌) (N := X _⦋n⦌)
    (AlternatingFaceMapComplex.obj X |>.d (n+1) n) x = _
  rw [AlternatingFaceMapComplex.obj_d_eq, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, sign_natCast]
  rfl

lemma d_place (h : i+1=j) (hi : -((n+1:ℕ):ℤ) = i) (x : X _⦋n+1⦌) :
    (simpCx X).d h (place X hi x) = place X (by omega) (boundary X x) :=
  ofChain_d_put (alt X) h hi x

lemma boundary_boundary (x : X _⦋n+1+1⦌) :
    boundary X (boundary X x) = 0 :=
  ConcreteCategory.congr_hom ((alt X).d_comp_d (n+1+1) (n+1) n) x

lemma simp_ext {Z : Cx} {f g : simpCx X ⟶ₖ Z}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌),
      f.f _ (place X rfl x) = g.f _ (place X rfl x)) : f = g :=
  ofChain_ext (alt X) h

def placeDesc {A : Type*} [AddCommGroup A]
    (f : ∀ {n : ℕ}, -(n:ℤ) = i → (X _⦋n⦌ →+ A)) :
    (simpCx X).E i →+ A :=
  ofChainAt (alt X) f

@[simp] lemma placeDesc_place {A : Type*} [AddCommGroup A]
    (f : ∀ {n : ℕ}, -(n:ℤ) = i → (X _⦋n⦌ →+ A))
    (hi : -(n:ℤ) = i) (x : X _⦋n⦌) :
    placeDesc X f (place X hi x) = f hi x :=
  ofChainAt_put (alt X) f hi x

section
variable {Z : Cx}
  (f : ∀ {n : ℕ} {i : ℤ}, -(n:ℤ) = i → (X _⦋n⦌ →+ Z.E i))

def simpDesc
    (zero : ∀ x : X _⦋0⦌, Z.d rfl (f rfl x) = 0)
    (succ : ∀ n (x : X _⦋n+1⦌), Z.d (by omega) (f rfl x) = f rfl (boundary X x)) :
    simpCx X ⟶ₖ Z :=
  ofChainDesc (alt X) f zero succ

@[simp] lemma simpDesc_place (zero succ)
    (hi : -(n:ℤ) = i) (x : X _⦋n⦌) :
    (simpDesc X f zero succ).f _ (place X hi x) = f hi x :=
  ofChainDesc_put (alt X) f zero succ hi x

end

/-- Scalar action on a simplicial abelian group. At ℤ use only
actions defeq the canonical one. -/
class SAScalar (R : Type*) [Ring R] where
  [module (k : SimplexCategoryᵒᵖ) : Module R (X.obj k)]
  map_smul {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l) (r : R) (x : X.obj k) :
    X.map f (r • x) = r • X.map f x

attribute [implicit_reducible] SAScalar.module
attribute [instance low] SAScalar.module

section

variable {R : Type*} [Ring R] [SAScalar X R]

lemma boundary_smul (r : R) (x : X _⦋n+1⦌) :
    boundary X (r • x) = r • boundary X x := by
  rw [boundary_apply, boundary_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [SimplicialObject.δ, SAScalar.map_smul, smul_comm]

instance : Scalar (simpCx X) R :=
  @ofChainScalar (alt X) R _ (fun n => SAScalar.module (X:=X) (R:=R) (Opposite.op ⦋n⦌))
    (fun _ => boundary_smul X)

lemma place_smul (hi : -(n:ℤ) = i) (r : R) (x : X _⦋n⦌) :
    place X hi (r • x) = r • place X hi x :=
  @ofChainPut_smul (alt X) i n R _
    (fun n => SAScalar.module (X:=X) (R:=R) (Opposite.op ⦋n⦌)) hi r x

end

variable {X} {Y Z : SimplicialObject AddCommGrpCat.{u}}

@[expose]
def altMap (f : X ⟶ Y) : alt X ⟶ alt Y :=
  (alternatingFaceMapComplex _).map f

@[expose]
def simpMap (f : X ⟶ Y) : simpCx X ⟶ₖ simpCx Y :=
  ofChainMap (altMap f)

@[simp]
lemma simpMap_place (f : X ⟶ Y) (hi : -(n:ℤ) = i) (x : X _⦋n⦌) :
    (simpMap f).f _ (place X hi x) = place Y hi (f.app _ x) :=
  ofChainMap_put (altMap f) hi x

@[simp] lemma simpMap_id : simpMap (𝟙 X) = Hom.id _ :=
  simp_ext _ fun n x => by rw [simpMap_place]; rfl

lemma simpMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    simpMap (f ≫ g) = (simpMap g).comp (simpMap f) :=
  simp_ext _ fun n x => by simp

end Simplicial

section SSet

variable (A : Type v) [AddCommGroup A] (X : SSet.{u})
  {k l : SimplexCategoryᵒᵖ} {i j : ℤ} {n : ℕ}

@[expose, implicit_reducible]
def copower : Type u ⥤ AddCommGrpCat.{max u v} where
  obj α := AddCommGrpCat.of (α →₀ A)
  map f := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom f)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Finsupp.mapDomain_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => Finsupp.mapDomain_comp (f:=f) (g:=g)

@[expose, implicit_reducible]
def free : SimplicialObject AddCommGrpCat :=
  { X ⋙ copower A with obj := fun k => AddCommGrpCat.of (X.obj k →₀ A) }

instance {R : Type*} [Ring R] [Module R A] : SAScalar (free A X) R where
  module k := inferInstanceAs (Module R (X.obj k →₀ A))
  map_smul f _ _ := Finsupp.mapDomain_smul (f := X.map f) _ _

/-- Simplicial chains. -/
abbrev chain : Cx := simpCx (free A X)

lemma chain_isLE : (chain A X).IsLE 0 := simpCx_isLE _

variable {A}

@[expose]
def atom (x : X.obj k) : A →+ (free A X).obj k :=
  Finsupp.singleAddHom x

@[simp]
lemma map_atom (f : k ⟶ l) (x : X.obj k) (a : A) :
    (free A X).map f (atom X x a) = atom X (X.map f x) a :=
  Finsupp.mapDomain_single (f := X.map f)

lemma atom_smul {R : Type*} [Ring R] [Module R A]
    (x : X.obj k) (r : R) (a : A) :
    atom X x (r • a) = r • atom X x a :=
  (Finsupp.smul_single ..).symm

/-- Chain corresponding to one simplex, as an additive map from coefficients. -/
@[expose]
def single (hi : -(n:ℤ) = i) (x : X _⦋n⦌) : A →+ (chain A X).E i :=
  (place _ hi).toAddMonoidHom.comp (atom X x)

@[simp]
lemma place_atom (hi : -(n:ℤ) = i) (x : X _⦋n⦌) (a : A) :
    place _ hi (atom X x a) = single X hi x a :=
  rfl

lemma single_smul {R : Type*} [Ring R] [Module R A]
    (hi : -(n:ℤ) = i) (x : X _⦋n⦌) (r : R) (a : A) :
    single X hi x (r • a) = r • single X hi x a := by
  rw [← place_atom, atom_smul, place_smul, place_atom]

lemma δ_atom (p : Fin (n+2)) (x : X _⦋n+1⦌) (a : A) :
    (free A X).δ p (atom X x a) = atom X (X.δ p x) a :=
  map_atom X _ x a

lemma boundary_atom (x : X _⦋n+1⦌) (a : A) :
    boundary _ (atom X x a) =
      ∑ p : Fin (n+2), sign p.val • atom X (X.δ p x) a := by
  simp only [boundary_apply, δ_atom]

lemma d_single (h : i+1=j) (hi : -((n+1:ℕ):ℤ) = i) (x : X _⦋n+1⦌) (a : A) :
    (chain A X).d h (single X hi x a) =
      ∑ p : Fin (n+2), sign p.val • single X (by omega) (X.δ p x) a := by
  rw [← place_atom, d_place, boundary_atom]
  simp

variable {X}

@[elab_as_elim]
lemma free_induction {P : (free A X).obj k → Prop} (c : (free A X).obj k)
    (zero : P 0)
    (add : ∀ c d, P c → P d → P (c + d))
    (atom : ∀ x a, P (atom X x a)) : P c :=
  Finsupp.induction_linear c zero add atom

@[elab_as_elim]
lemma chain_induction {P : (chain A X).E i → Prop} (c : (chain A X).E i)
    (zero : P 0)
    (add : ∀ c d, P c → P d → P (c + d))
    (single : ∀ n hi (x : X _⦋n⦌) (a : A), P (single X hi x a)) :
    P c := by
  rcases neg_nat_or_pos i with ⟨n,rfl⟩|hi
  · obtain ⟨b,rfl⟩ := (place _ rfl).surjective c
    induction b using free_induction with
    | zero => rwa [map_zero]
    | add b b' h h' => rw [map_add]; exact add _ _ h h'
    | atom => rw [place_atom]; apply single
  · have := chain_isLE A X _ hi
    rwa [Subsingleton.elim c 0]

lemma chain_ext {Z : Cx} {f g : chain A X ⟶ₖ Z}
    (h : ∀ n (x : X _⦋n⦌) (a : A),
      f.f _ (single X rfl x a) = g.f _ (single X rfl x a)) : f = g := by
  ext o c
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | single n ho => subst o; apply h

variable (X)

@[expose]
def atomDesc {B : Type*} [AddCommGroup B] (f : X.obj k → A →+ B) :
    (free A X).obj k →+ B :=
  Finsupp.liftAddHom f

@[simp] lemma atomDesc_atom {B : Type*} [AddCommGroup B]
    (f : X.obj k → A →+ B) (x : X.obj k) (a : A) :
    atomDesc X f (atom X x a) = f x a :=
  Finsupp.liftAddHom_apply_single ..

def singleDesc {B : Type*} [AddCommGroup B]
    (f : ∀ {n : ℕ}, -(n:ℤ) = i → X _⦋n⦌ → A →+ B) :
    (chain A X).E i →+ B :=
  placeDesc _ fun h => atomDesc X (f h)

@[simp] lemma singleDesc_single {B : Type*} [AddCommGroup B]
    (f : ∀ {n : ℕ}, -(n:ℤ) = i → X _⦋n⦌ → A →+ B)
    (hi : -(n:ℤ) = i) (x : X _⦋n⦌) (a : A) :
    singleDesc X f (single X hi x a) = f hi x a := by
  rw [singleDesc, ← place_atom, placeDesc_place, atomDesc_atom]

section
variable {Z : Cx}
  (f : ∀ {n : ℕ} {i : ℤ}, -(n:ℤ) = i → X _⦋n⦌ → A →+ Z.E i)

def chainDesc
    (zero : ∀ (x : X _⦋0⦌) a, Z.d rfl (f rfl x a) = 0)
    (succ : ∀ n (x : X _⦋n+1⦌) a,
      Z.d (by omega) (f rfl x a) = ∑ p : Fin (n+2), sign p.val • f rfl (X.δ p x) a) :
    chain A X ⟶ₖ Z := by
  refine simpDesc _ (fun h => atomDesc X (f h)) ?_ ?_
  · intro c
    induction c using free_induction with
    | zero => simp only [map_zero]
    | add _ _ h h' => simp only [map_add,add_zero,h,h']
    | atom => rw [atomDesc_atom, zero]
  · intro n c
    induction c using free_induction with
    | zero => simp only [map_zero]
    | add _ _ h h' => simp only [map_add,h,h']
    | atom => simp only [atomDesc_atom, boundary_atom, map_sum, map_zsmul]; apply succ

@[simp] lemma chainDesc_single (zero succ)
    (hi : -(n:ℤ) = i) (x : X _⦋n⦌) (a : A) :
    (chainDesc X f zero succ).f _ (single X hi x a) = f hi x a := by
  rw [chainDesc, ← place_atom, simpDesc_place, atomDesc_atom]

end

variable (A) {X} {Y Z : SSet.{u}}

@[expose]
def freeMap (f : X ⟶ Y) : free A X ⟶ free A Y :=
  Functor.whiskerRight f (copower A)

@[simp] lemma freeMap_atom (f : X ⟶ Y) (x : X.obj k) (a : A) :
    (freeMap A f).app k (atom X x a) = atom Y (f.app _ x) a :=
  Finsupp.mapDomain_single (f := f.app k)

/-- Functorial map on chains. -/
@[expose]
def chainMap (f : X ⟶ Y) : chain A X ⟶ₖ chain A Y :=
  simpMap (freeMap A f)

@[simp]
lemma chainMap_single (f : X ⟶ Y) (hi : -(n:ℤ) = i) (x : X _⦋n⦌) (a : A) :
    (chainMap A f).f _ (single X hi x a) = single Y hi (f.app _ x) a := by
  rw [chainMap, ← place_atom, simpMap_place, freeMap_atom, place_atom]

@[simp]
lemma chainMap_id : chainMap A (𝟙 X) = Hom.id _ :=
  chain_ext fun n x a => by rw [chainMap_single]; rfl

lemma chainMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    chainMap A (f ≫ g) = (chainMap A g).comp (chainMap A f) :=
  chain_ext fun n x a => by simp

variable {A}

lemma linear_of_single {W : Cx} (f : chain A X ⟶ₖ W)
    (R : Type*) [Ring R] [Module R A] [W.Scalar R]
    (h : ∀ n (x : X _⦋n⦌) (r : R) (a : A),
      f.f _ (single X rfl x (r • a)) = r • f.f _ (single X rfl x a)) :
    f.Linear R := by
  intro o r c
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => rw [smul_add, map_add, h, h', map_add, smul_add]
  | single n ho => subst o; rw [← single_smul]; apply h

variable (A)

lemma chainMap_linear (f : X ⟶ Y) (R : Type*) [Ring R] [Module R A] :
    (chainMap A f).Linear R :=
  linear_of_single _ _ fun n x r a => by rw [chainMap_single, chainMap_single, single_smul]

@[expose, implicit_reducible]
def chainFunctor : SSet.{u} ⥤ Cx where
  obj := chain A
  map := chainMap A
  map_id _ := chainMap_id A
  map_comp := chainMap_comp A

instance {R : Type*} [Ring R] [Module R A] :
    ScalarF R (chainFunctor.{u} A) where
  scalar X := inferInstanceAs ((chain A X).Scalar R)
  linear f := chainMap_linear _ f _

variable {A} (X)
  {B : Type*} [AddCommGroup B] {B' : Type*} [AddCommGroup B']

def chainCoeff (f : A →+ B) : chain A X ⟶ₖ chain B X :=
  chainDesc _ (fun h x => (single X h x).comp f)
    (fun _ _ => (chain_isLE _ _ _ (by decide)).allEq _ _)
    (fun _ _ _ => d_single ..)

@[simp]
lemma chainCoeff_single (f : A →+ B) (hi : -(n:ℤ) = i) (x : X _⦋n⦌) (a : A) :
    (chainCoeff X f).f _ (single X hi x a) = single X hi x (f a) := by
  rw [chainCoeff, chainDesc_single]; rfl

@[simp]
lemma chainCoeff_id : chainCoeff X (AddMonoidHom.id A) = Hom.id _ :=
  chain_ext fun n x a => by rw [chainCoeff_single]; rfl

lemma chainCoeff_comp (g : B →+ B') (f : A →+ B) :
    chainCoeff X (g.comp f) = (chainCoeff X g).comp (chainCoeff X f) :=
  chain_ext fun n x a => by simp

variable {X}

lemma chainCoeff_nat (f : A →+ B) (g : X ⟶ Y) :
    (chainCoeff Y f).comp (chainMap A g) =
      (chainMap B g).comp (chainCoeff X f) :=
  chain_ext fun n x a => by simp

lemma d_single_one (x : X _⦋1⦌) (a : A) :
    (chain A X).d (i := -1) (j := 0) (by decide) (single X (by decide) x a) =
      single X (i := 0) (by decide) (X.δ 0 x) a - single X (i := 0) (by decide) (X.δ 1 x) a := by
  rw [d_single (n := 0), Fin.sum_univ_two]
  simp [sub_eq_add_neg]

lemma cycle_chain_zero (c : (chain A X).E 0) : (chain A X).Cycle c :=
  (chain_isLE _ _ _ (by decide)).allEq _ _

/-- Shorthand for rational chains. -/
abbrev chains (X : SSet) : Cx := chain ℚ X

abbrev chainsMap (f : X ⟶ Y) : chains X ⟶ₖ chains Y := chainMap ℚ f

end SSet

section Bar

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]

/-- Rational chains on the nerve of C. -/
abbrev bar (C : Type u) [Category.{v} C] : Cx :=
  chains (nerve C)

abbrev barMap (F : C ⥤ D) : bar C ⟶ₖ bar D :=
  chainsMap (nerveMap F)

@[simp]
lemma barMap_id : barMap (𝟭 C) = Hom.id _ :=
  chainMap_id _

lemma barMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    barMap (F ⋙ G) = (barMap G).comp (barMap F) :=
  chainMap_comp _ (nerveMap F) (nerveMap G)

/-- Degree zero chain of an object. -/
@[expose]
def vertex (x : C) : (bar C).E 0 :=
  single (nerve C) (n := 0) (by decide) (ComposableArrows.mk₀ x) 1

@[simp] lemma cycle_vertex (x : C) : (bar C).Cycle (vertex x) :=
  cycle_chain_zero _

@[simp] lemma barMap_vertex (F : C ⥤ D) (x : C) :
    (barMap F).f 0 (vertex x) = vertex (F.obj x) := by
  erw [vertex, chainMap_single, nerveMap_app_mk₀]
  rfl

/-- Class of an object. -/
@[expose]
def point (x : C) : (bar C).H 0 :=
  (bar C).cl (vertex x)

@[simp] lemma barMap_point (F : C ⥤ D) (x : C) :
    (barMap F).H 0 (point x) = point (F.obj x) := by
  simp [point]

/-- Degree -1 chain of a morphism. -/
@[expose]
def edge {x y : C} (f : x ⟶ y) : (bar C).E (-1) :=
  single (nerve C) (n := 1) (by decide) (ComposableArrows.mk₁ f) 1

@[simp] lemma barMap_edge (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    (barMap F).f _ (edge f) = edge (F.map f) := by
  erw [edge, chainMap_single, nerveMap_app_mk₁]
  rfl

lemma d_edge {x y : C} (f : x ⟶ y) :
    (bar C).d (by decide) (edge f) = vertex y - vertex x := by
  erw [edge, d_single_one, vertex, vertex]
  have a : (nerve C).δ (n:=0) 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ y :=
    ComposableArrows.ext₀ rfl
  have b : (nerve C).δ (n:=0) 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ x :=
    ComposableArrows.ext₀ rfl
  rw [a,b]

lemma point_eq {x y : C} (f : x ⟶ y) : point x = point y := by
  symm
  rw [point, point, Cx.cl_eq_cl (cycle_vertex y) (cycle_vertex x), ← d_edge f]
  apply bdry_d

@[simp] lemma cycle_edge {x : C} (f : x ⟶ x) :
    (bar C).Cycle (edge f) := by
  rw [cycle_iff (j := 0) (by decide), d_edge, sub_self]

end Bar

end OAI.NumberTheory.Transcendence.SC
