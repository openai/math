module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.Simplex
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Singular cochains

`OAI.NumberTheory.Transcendence.Betti.cochain A X` is the singular cochain complex
with coefficients in an additive group `A` (`Type`). Its cohomology is the
usual singular cohomology of the space `X` (`Type`). Degrees are integers.
The differential is the alternating sum of faces with signs starting +.
We use unnormalized cochains. `pull A f` and `post X g` act by pullback in
spaces and postcomposition on coefficients. `cochains A` is the functor
`TopCatᵒᵖ ⥤ Cx`.

More generally we construct the cochain complex of a simplicial set
in namespace `SS` here; this also lets us use variants such as smooth
simplices with exactly the same conventions. See elsewhere for
comparison to Mathlib singular set/chains and the `Cx` Mathlib bridge.
-/

@[expose] public section

noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

/-! ## Double alternating sums -/

section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

/-- Alternating sum starting with +. -/
def altSum (f : Fin n → A) : A :=
  ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • f i

lemma map_altSum (g : A →+ B) (f : Fin n → A) :
    g (altSum f) = altSum fun i => g (f i) := by simp [altSum]

@[simp] lemma altSum_zero : altSum (fun _ : Fin n => (0 : A)) = 0 := by simp [altSum]

lemma altSum_add (f g : Fin n → A) :
    altSum (fun i => f i + g i) = altSum f + altSum g := by
  simp [altSum, smul_add, Finset.sum_add_distrib]

lemma altSum_sub (f g : Fin n → A) :
    altSum (fun i => f i - g i) = altSum f - altSum g := by
  simp [altSum, smul_sub, Finset.sum_sub_distrib]

@[simp] lemma altSum_nil (f : Fin 0 → A) : altSum f = 0 := by simp [altSum]

lemma altSum_succ (f : Fin (n + 1) → A) :
    altSum f = f 0 - altSum fun i => f i.succ := by
  rw [altSum, Fin.sum_univ_succ]
  simp [pow_succ, altSum, sub_eq_add_neg]

lemma altSum_altSum (f : Fin (n + 1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f i.castSucc j = f j.succ i) :
    altSum (fun i => altSum (f i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altSum_succ]
    have e : (fun i : Fin (n + 1) => altSum (f i.succ)) =
        fun i => f 0 i - altSum (fun j => f i.succ j.succ) := by
      funext i
      rw [altSum_succ, ← h 0 i (Fin.zero_le i)]
      rfl
    have e' := ih (fun i j => f i.succ j.succ)
      (fun i j hij => h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij))
    rw [e, altSum_sub, e', sub_zero, sub_self]

end

/-! ## Cochains of a simplicial set -/

namespace SS

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {K L M : SSet.{0}} {i j : ℤ} {n : ℕ}

/-- Generators indexing the cochains in a given degree. -/
def Gen (K : SSet.{0}) : ℤ → Type
  | .ofNat n => K _⦋n⦌
  | .negSucc _ => Empty

instance : IsEmpty (Gen K (.negSucc n)) := inferInstanceAs (IsEmpty Empty)

def Gen.map (f : K ⟶ L) : {i : ℤ} → Gen K i → Gen L i
  | .ofNat _ => f.app _
  | .negSucc _ => fun s => s

def dNat : (Gen K n → A) →+ (Gen K ((n + 1 : ℕ) : ℤ) → A) where
  toFun x s := altSum fun i => x (K.δ i s)
  map_zero' := funext fun _ => altSum_zero
  map_add' _ _ := funext fun _ => altSum_add _ _

def diff (h : i + 1 = j) : (Gen K i → A) →+ (Gen K j → A) := by
  subst j
  exact match i with
    | .ofNat n => dNat (n := n)
    | .negSucc _ => 0

/-- Unnormalized cochain complex of a simplicial set. -/
@[implicit_reducible] def cochain (A : Type) [AddCommGroup A] (K : SSet.{0}) : Cx where
  E i := .of (Gen K i → A)
  d h := diff h
  d_d {i j k} h g x := by
    subst k j
    cases i with
    | negSucc n =>
      change diff _ (0 : Gen K (Int.negSucc n + 1) → A) = 0
      exact map_zero _
    | ofNat n =>
      funext s
      change altSum (fun i : Fin (n + 3) => altSum fun j => x (K.δ j (K.δ i s))) = 0
      apply altSum_altSum
      intro i j hij
      exact congrArg x (ConcreteCategory.congr_hom (K.δ_comp_δ hij).symm s)

instance neg_subsingleton (n : ℕ) : Subsingleton ((cochain A K).E (.negSucc n)) :=
  inferInstanceAs (Subsingleton (Gen K (.negSucc n) → A))

lemma isGE : (cochain A K).IsGE 0 := by
  rintro (n|_) h
  · change (n : ℤ) < 0 at h
    omega
  · infer_instance

/-- Evaluate cochains in nonnegative degrees. The redundant degree proof
is for robustness over degree expressions not syntactically a cast
from the naturals. E.g., `eval 2 (by rfl) x s`. -/
def eval (n : ℕ) (h : (n : ℤ) = i) : (cochain A K).E i ≃+ (K _⦋n⦌ → A) := by
  subst i
  exact AddEquiv.refl _

lemma ext (n : ℕ) (h : (n : ℤ) = i) {x y : (cochain A K).E i}
    (e : ∀ s, eval n h x s = eval n h y s) : x = y :=
  (eval n h).injective (funext e)

lemma eval_d (h : ((n + 1 : ℕ) : ℤ) = j) (g : i + 1 = j)
    (x : (cochain A K).E i) (s : K _⦋n + 1⦌) :
    eval (n + 1) h ((cochain A K).d g x) s =
      altSum fun j => eval n (by omega) x (K.δ j s) := by
  obtain rfl : i = n := by omega
  subst j
  rfl

lemma cycle_iff (n : ℕ) (h : (n : ℤ) = i) (x : (cochain A K).E i) :
    (cochain A K).Cycle x ↔
      ∀ s : K _⦋n + 1⦌, (altSum fun j => eval n h x (K.δ j s)) = 0 := by
  subst i
  exact ⟨fun e s => congrFun e s, fun e => funext e⟩

/-- Pullback of simplicial cochains. -/
def pull (A : Type) [AddCommGroup A] (f : K ⟶ L) : cochain A L ⟶ₖ cochain A K where
  f _ :=
    { toFun := fun x s => x (Gen.map f s)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm {i j} h x := by
    subst j
    cases i with
    | negSucc n => rfl
    | ofNat n =>
      funext s
      change altSum (fun j => x (f.app _ (K.δ j s))) =
        altSum (fun j => x (L.δ j (f.app _ s)))
      exact congrArg altSum (funext fun j => congrArg x
        (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ j).op) s))

@[simp] lemma eval_pull (f : K ⟶ L) (h : (n : ℤ) = i)
    (x : (cochain A L).E i) (s : K _⦋n⦌) :
    eval n h ((pull A f).f i x) s = eval n h x (f.app _ s) := by
  subst i; rfl

@[simp] lemma pull_id : pull A (𝟙 K) = Cx.Hom.id _ := by
  ext i x
  cases i <;> rfl

@[simp] lemma pull_comp (f : K ⟶ L) (g : L ⟶ M) :
    pull A (f ≫ g) = (pull A f).comp (pull A g) := by
  ext i x
  cases i <;> rfl

/-- Change of coefficients. -/
def post (K : SSet.{0}) (f : A →+ B) : cochain A K ⟶ₖ cochain B K where
  f _ :=
    { toFun := fun x s => f (x s)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }
  comm {i j} h x := by
    subst j
    funext s
    cases i with
    | negSucc n => exact (map_zero f).symm
    | ofNat n => exact (map_altSum f (fun j => x (K.δ j s))).symm

@[simp] lemma eval_post (f : A →+ B) (h : (n : ℤ) = i)
    (x : (cochain A K).E i) (s : K _⦋n⦌) :
    eval n h ((post K f).f i x) s = f (eval n h x s) := by
  subst i; rfl

@[simp] lemma post_id : post K (AddMonoidHom.id A) = Cx.Hom.id _ := rfl

@[simp] lemma post_comp (g : B →+ C) (f : A →+ B) :
    post K (g.comp f) = (post K g).comp (post K f) := rfl

@[simp] lemma post_zero : post K (0 : A →+ B) = 0 := rfl

@[simp] lemma post_add (f g : A →+ B) : post K (f + g) = post K f + post K g := rfl

lemma post_pull (f : A →+ B) (g : K ⟶ L) :
    (post K f).comp (pull A g) = (pull B g).comp (post L f) := rfl

/-- Augmentation by constant 0-cocycles. -/
def aug (K : SSet.{0}) : A →+ (cochain A K).E 0 where
  toFun a _ := a
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_aug (a : A) (s : K _⦋0⦌) :
    eval 0 (by rfl) (aug K a) s = a := rfl

@[simp] lemma cycle_aug (a : A) : (cochain A K).Cycle (aug K a) := by
  rw [cycle_iff 0 (by rfl)]
  simp [altSum_succ]

@[simp] lemma pull_aug (f : K ⟶ L) (a : A) :
    (pull A f).f 0 (aug L a) = aug K a := rfl

@[simp] lemma post_aug (f : A →+ B) (a : A) :
    (post K f).f 0 (aug K a) = aug K (f a) := rfl

end SS

/-! ## Singular simplices -/

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {i j : ℤ} {n m k : ℕ}

/-- The topological standard simplex, in barycentric coordinates, with
the vertex ordering 0 to n. -/
abbrev simplex (n : ℕ) : Type := ↥(barycentricSimplex (Fin (n + 1)))

def vertex (j : Fin (n + 1)) : simplex n :=
  BarycentricSimplex.vertex j

def simplexMap (f : Fin (n + 1) → Fin (m + 1)) : C(simplex n, simplex m) :=
  ⟨_, BarycentricSimplex.continuous_map f⟩

@[simp] lemma simplexMap_id : simplexMap id = ContinuousMap.id (simplex n) :=
  ContinuousMap.ext fun x => BarycentricSimplex.map_id_apply x

lemma simplexMap_comp (g : Fin (m + 1) → Fin (k + 1)) (f : Fin (n + 1) → Fin (m + 1)) :
    simplexMap (g ∘ f) = (simplexMap g).comp (simplexMap f) :=
  ContinuousMap.ext fun x => (BarycentricSimplex.map_comp_apply f g x).symm

@[simp] lemma simplexMap_vertex (f : Fin (n + 1) → Fin (m + 1)) (j : Fin (n + 1)) :
    simplexMap f (vertex j) = vertex (f j) :=
  BarycentricSimplex.map_vertex f j

/-- Insert zero at coordinate j. -/
def face (j : Fin (n + 2)) : C(simplex n, simplex (n + 1)) :=
  simplexMap j.succAbove

@[simp] lemma face_vertex (j : Fin (n + 2)) (p : Fin (n + 1)) :
    face j (vertex p) = vertex (j.succAbove p) :=
  simplexMap_vertex _ _

/-- Singular set; we use this (naturally isomorphic) model of
`TopCat.toSSet.obj` to get simplices definitionally `C(simplex n, X)`. -/
def sing (X : Type) [TopologicalSpace X] : SSet.{0} where
  obj n := C(simplex n.unop.len, X)
  map f := ↾fun s => s.comp (simplexMap f.unop)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change s.comp (simplexMap id) = s
    rw [simplexMap_id, ContinuousMap.comp_id]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change s.comp (simplexMap (f.unop ∘ g.unop)) =
      (s.comp (simplexMap f.unop)).comp (simplexMap g.unop)
    rw [simplexMap_comp]
    rfl

def singMap (f : C(X, Y)) : sing X ⟶ sing Y where
  app _ := ↾fun s => f.comp s
  naturality _ _ _ := rfl

@[simp] lemma singMap_id : singMap (ContinuousMap.id X) = 𝟙 _ := rfl

@[simp] lemma singMap_comp (f : C(Y, Z)) (g : C(X, Y)) :
    singMap (f.comp g) = singMap g ≫ singMap f := rfl

/-! ## Singular cochains -/

/-- Singular cochain complex of a space with coefficients `A`. -/
abbrev cochain (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] : Cx :=
  SS.cochain A (sing X)

/-- Singular cohomology. -/
abbrev cohom (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (i : ℤ) :
    AddCommGrpCat.{0} :=
  (cochain A X).H i

lemma isGE : (cochain A X).IsGE 0 := SS.isGE

/-- Evaluate singular cochains in nonnegative degrees. Typical usage:
`eval 2 (by rfl) x s`. -/
def eval (n : ℕ) (h : (n : ℤ) = i) :
    (cochain A X).E i ≃+ (C(simplex n, X) → A) :=
  SS.eval n h

lemma eval_ext (n : ℕ) (h : (n : ℤ) = i) {x y : (cochain A X).E i}
    (e : ∀ s, eval n h x s = eval n h y s) : x = y :=
  (eval n h).injective (funext e)

lemma eval_d (h : ((n + 1 : ℕ) : ℤ) = j) (g : i + 1 = j)
    (x : (cochain A X).E i) (s : C(simplex (n + 1), X)) :
    eval (n + 1) h ((cochain A X).d g x) s =
      altSum fun j => eval n (by omega) x (s.comp (face j)) :=
  SS.eval_d h g x s

lemma cycle_iff (n : ℕ) (h : (n : ℤ) = i) (x : (cochain A X).E i) :
    (cochain A X).Cycle x ↔
      ∀ s : C(simplex (n + 1), X), (altSum fun j => eval n h x (s.comp (face j))) = 0 :=
  SS.cycle_iff n h x

/-- Pullback on singular cochains. -/
abbrev pull (A : Type) [AddCommGroup A] (f : C(X, Y)) : cochain A Y ⟶ₖ cochain A X :=
  SS.pull A (singMap f)

@[simp] lemma pull_id : pull A (ContinuousMap.id X) = Cx.Hom.id _ :=
  SS.pull_id

@[simp] lemma pull_comp (f : C(Y, Z)) (g : C(X, Y)) :
    pull A (f.comp g) = (pull A g).comp (pull A f) :=
  SS.pull_comp (singMap g) (singMap f)

@[simp] lemma eval_pull (f : C(X, Y)) (h : (n : ℤ) = i)
    (x : (cochain A Y).E i) (s : C(simplex n, X)) :
    eval n h ((pull A f).f i x) s = eval n h x (f.comp s) :=
  SS.eval_pull (singMap f) h x s

/-- The singular cochain functor. -/
abbrev cochains (A : Type) [AddCommGroup A] : TopCat.{0}ᵒᵖ ⥤ Cx where
  obj X := cochain A X.unop
  map f := pull A f.unop.hom
  map_id _ := pull_id
  map_comp f g := pull_comp f.unop.hom g.unop.hom

lemma cochains_obj (X : TopCat.{0}ᵒᵖ) : (cochains A).obj X = cochain A X.unop := rfl

lemma cochains_map {X Y : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) :
    (cochains A).map f = pull A f.unop.hom := rfl

/-- Change of coefficients. -/
abbrev post (X : Type) [TopologicalSpace X] (f : A →+ B) : cochain A X ⟶ₖ cochain B X :=
  SS.post _ f

@[simp] lemma eval_post (f : A →+ B) (h : (n : ℤ) = i)
    (x : (cochain A X).E i) (s : C(simplex n, X)) :
    eval n h ((post X f).f i x) s = f (eval n h x s) :=
  SS.eval_post f h x s

@[simp] lemma post_id : post X (AddMonoidHom.id A) = Cx.Hom.id _ := rfl

@[simp] lemma post_comp (g : B →+ C) (f : A →+ B) :
    post X (g.comp f) = (post X g).comp (post X f) := rfl

@[simp] lemma post_zero : post X (0 : A →+ B) = 0 := rfl

@[simp] lemma post_add (f g : A →+ B) : post X (f + g) = post X f + post X g := rfl

lemma post_pull (f : A →+ B) (g : C(X, Y)) :
    (post X f).comp (pull A g) = (pull B g).comp (post Y f) := rfl

def postNat (f : A →+ B) : cochains A ⟶ cochains B where
  app X := post X.unop f
  naturality _ _ _ := rfl

lemma postNat_app (f : A →+ B) (X : TopCat.{0}ᵒᵖ) :
    (postNat f).app X = post X.unop f := rfl

@[simp] lemma postNat_id : postNat (AddMonoidHom.id A) = 𝟙 _ := rfl

@[simp] lemma postNat_comp (g : B →+ C) (f : A →+ B) :
    postNat (g.comp f) = postNat f ≫ postNat g := rfl

/-- Constant singular 0-cocycles. -/
def aug (X : Type) [TopologicalSpace X] : A →+ (cochain A X).E 0 :=
  SS.aug _

@[simp] lemma eval_aug (a : A) (s : C(simplex 0, X)) :
    eval 0 (by rfl) (aug X a) s = a := rfl

@[simp] lemma cycle_aug (a : A) : (cochain A X).Cycle (aug X a) := SS.cycle_aug a

@[simp] lemma pull_aug (f : C(X, Y)) (a : A) :
    (pull A f).f 0 (aug Y a) = aug X a := rfl

@[simp] lemma post_aug (f : A →+ B) (a : A) :
    (post X f).f 0 (aug X a) = aug X (f a) := rfl

/-- Classes of constants in singular cohomology. -/
def constClass (X : Type) [TopologicalSpace X] : A →+ cohom A X 0 where
  toFun a := (cochain A X).cl (aug X a)
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp] lemma cl_aug (a : A) :
    (cochain A X).cl (aug X a) = constClass X a := rfl

@[simp] lemma pull_constClass (f : C(X, Y)) (a : A) :
    (pull A f).H 0 (constClass Y a) = constClass X a := by
  rw [← cl_aug, Cx.Hom.H_cl _ (cycle_aug a), pull_aug, cl_aug]

@[simp] lemma post_constClass (f : A →+ B) (a : A) :
    (post X f).H 0 (constClass X a) = constClass X (f a) := by
  rw [← cl_aug, Cx.Hom.H_cl _ (cycle_aug a), post_aug, cl_aug]

instance [IsEmpty X] : Subsingleton ((cochain A X).E i) := by
  cases i with
  | ofNat n =>
    constructor
    intro x y
    refine eval_ext n rfl fun s => ?_
    exact isEmptyElim (s (vertex 0))
  | negSucc => infer_instance

lemma pull_surjective (f : C(X, Y)) (hf : Function.Injective f) :
    Function.Surjective ((pull A f).f i) := by
  cases i with
  | ofNat n =>
    have hinj : Function.Injective (f.comp : C(simplex n, X) → _) := by
      intro s t h
      ext p
      exact hf (DFunLike.congr_fun h p)
    exact hinj.surjective_comp_right (γ := A)
  | negSucc => exact fun _ => ⟨0, Subsingleton.elim ..⟩

lemma pull_bijective (f : C(X, Y)) (hf : IsHomeomorph f) :
    Function.Bijective ((pull A f).f i) := by
  refine ⟨?_, pull_surjective _ hf.bijective.1⟩
  let g : C(Y, X) := (hf.homeomorph f).symm
  have h : f.comp g = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => (hf.homeomorph f).apply_symm_apply y
  intro x y e
  have e' : ((pull A g).comp (pull A f)).f i x =
      ((pull A g).comp (pull A f)).f i y := congrArg ((pull A g).f i) e
  rwa [← pull_comp, h, pull_id] at e'

lemma pull_qiso_of_homeo (f : C(X, Y)) (hf : IsHomeomorph f) :
    (pull A f).Qiso :=
  (pull A f).qiso_of_bijective fun _ => pull_bijective f hf

end OAI.NumberTheory.Transcendence.Betti
