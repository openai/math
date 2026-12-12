import OAI.RepresentationTheory.Graded.MatrixDiagram
import OAI.RepresentationTheory.Graded.SlotActions

/-!
Matrix systems with two charges and their compatibility with tensor products of diagrams.
-/

/-! Regular kernel and a single mark at kernel level. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

inductive ChargeSplit : Bool → Bool → Bool → Prop
  | unmarked : ChargeSplit false false false
  | left : ChargeSplit true true false
  | right : ChargeSplit true false true

namespace ChargeSplit

theorem swap {d l r} (p : ChargeSplit d l r) : ChargeSplit d r l := by cases p <;> constructor

theorem nil (d : Bool) : ChargeSplit d false d := by cases d <;> constructor

end ChargeSplit

set_option genInjectivity false

structure ChargedSystem (J : Type u) [Category.{v} J] [HasProjections J] where
  obj (x : J) (d : Bool) : Cochain
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) : obj x d ⟶ obj y d
  map_id (x : J) (d : Bool) : map (Active.id x) d = 𝟙 _
  map_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
      (hf : Active f) (hg : Active g) (d : Bool) :
    map (hf.comp hg) d = map hf d ≫ map hg d
  unit {x : J} (hx : IsEmpty (Slot x)) : obj x false ⟶ 𝟙_ Cochain
  split_empty {x : J} (hx : IsEmpty (Slot x)) : Subsingleton (obj x true)
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    obj x i ⟶ obj a j ⊗ obj b k
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
      {i j k} (w : ChargeSplit i j k) :
    map hf i ≫ split cy w = split cx w ≫ (map hl j ⊗ₘ map hr k)
  flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) :
    split c.flip w.swap = split c w ≫ (β_ _ _).hom
  cons {x e : J} {p : x ⟶ e} {q : x ⟶ x} (c : Cuts p q)
      (eq : q = 𝟙 x) (he : IsEmpty (Slot e)) (d : Bool) :
    split c (.nil d) ≫ unit he ▷ obj x d = (λ_ _).inv
  coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h)
      {o a₀ b₀ c₀ ab₀ bc₀}
      (wd : ChargeSplit ab₀ a₀ b₀) (we : ChargeSplit bc₀ b₀ c₀)
      (wf : ChargeSplit o ab₀ c₀) (wg : ChargeSplit o a₀ bc₀) :
    split f wf ≫ split d wd ▷ obj c c₀ ≫ (α_ _ _ _).hom =
      split g wg ≫ obj a a₀ ◁ split e we

attribute [reassoc] ChargedSystem.map_comp ChargedSystem.natural ChargedSystem.flip
  ChargedSystem.cons ChargedSystem.coassoc

structure ChargedSystem.Hom (F G : ChargedSystem J) where
  app (x : J) (d : Bool) : F.obj x d ⟶ G.obj x d
  natural {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) :
    F.map hf d ≫ app y d = app x d ≫ G.map hf d
  unit {x : J} (he : IsEmpty (Slot x)) :
    app x false ≫ G.unit he = F.unit he
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) :
    app x i ≫ G.split c w = F.split c w ≫ (app a j ⊗ₘ app b k)

attribute [reassoc] ChargedSystem.Hom.natural ChargedSystem.Hom.unit ChargedSystem.Hom.split

variable {G : Type} [Group G] {O : CoordinateRing G} {L : SlotSystem J}

/-- Square coordinates at a location. -/
abbrev doubles (O : CoordinateRing G) (I : Type) := (powers O I).prod (powers O I)

abbrev SlotSystem.pull2 (L : SlotSystem J) {f : x ⟶ y} (hf : Active f) :=
  MonoidHom.prodMap (L.pullHom (G := G) hf) (L.pullHom (G := G) hf)

abbrev SlotSystem.part2 (L : SlotSystem J) {p : x ⟶ a} (hp : Projects p)
    (g : (L.slotsAt x → G) × (L.slotsAt x → G)) :=
  (L.part hp g.1, L.part hp g.2)

/-- Compatible two-sided action. -/
structure ChargedSystem.Doubled (L : SlotSystem J)
    (O : CoordinateRing G) extends ChargedSystem J where
  act (x : J) (d : Bool) : RationalRep (doubles O (L.slotsAt x)) (obj x d)
  act_map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) :
    IntertwinesAlong (L.pull2 hf) (act x d) (act y d) (chainMap (map hf d))
  act_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (g) (t) :
    chainMap (split c w) (act x i g t) =
      TensorProduct.map (act a j (L.part2 c.fst g)) (act b k (L.part2 c.snd g))
        (chainMap (split c w) t)

structure ChargedSystem.Doubled.Hom (F K : ChargedSystem.Doubled L O)
    extends ChargedSystem.Hom F.toChargedSystem K.toChargedSystem where
  equi (x : J) (d : Bool) : (F.act x d).Intertwines (K.act x d) (chainMap (app x d))

/-- Two-sided dg module. -/
structure BimoduleActions {A : Type} [Ring A] [_root_.Algebra ℂ A]
    (F : DGAlgebra ℂ A)
    {K : Type} [AddCommGroup K] [Module ℂ K] (D : Complex ℂ K) where
  left : A →ₗ[ℂ] K →ₗ[ℂ] K
  right : K →ₗ[ℂ] A →ₗ[ℂ] K
  left_ok : IsChainPairing F.toComplex D D left
  right_ok : IsChainPairing D F.toComplex D right
  left_one (k : K) : left 1 k = k
  right_one (k : K) : right k 1 = k
  left_mul (a b : A) (k : K) : left (a*b) k = left a (left b k)
  right_mul (k : K) (a b : A) : right k (a*b) = right (right k a) b
  middle (a : A) (k : K) (b : A) : left a (right k b) = right (left a k) b

namespace BimoduleActions

variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {K M : Type} [AddCommGroup K] [AddCommGroup M] [Module ℂ K] [Module ℂ M]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B} {D : Complex ℂ K} {E : Complex ℂ M}

structure Tracks (s : BimoduleActions F D) (t : BimoduleActions T E) (f g : A → B) (l : K →ₗ[ℂ] M) :
    Prop where
  left (a : A) (k : K) : l (s.left a k) = t.left (f a) (l k)
  right (k : K) (a : A) : l (s.right k a) = t.right (l k) (g a)

end BimoduleActions

variable {D : TensorCoefficients J}

structure KernelSystem (α : D.Action L O) extends ChargedSystem.Doubled L O where
  equivariantComplex (x : J) (d : Bool) : EquivariantComplex (obj x d).cx (act x d)
  bimoduleActions (x : J) (d : Bool) : BimoduleActions (D.dg x) (obj x d).cx
  bimoduleActions_act (x : J) (d : Bool) (g) :
    (bimoduleActions x d).Tracks (bimoduleActions x d) (α.act x g.1) (α.act x g.2) (act x d g)
  bimoduleActions_map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) :
    (bimoduleActions x d).Tracks (bimoduleActions y d) (D.map hf) (D.map hf) (chainMap (map hf d))
  left_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (v) (t) :
    chainMap (split c w) ((bimoduleActions x i).left v t) =
      tensorPair (D.dg b).toGrading (obj a j).cx.toGrading (bimoduleActions a j).left (bimoduleActions b k).left
        (D.split c v) (chainMap (split c w) t)
  right_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (t) (v) :
    chainMap (split c w) ((bimoduleActions x i).right t v) =
      tensorPair (obj b k).cx.toGrading (D.dg a).toGrading (bimoduleActions a j).right (bimoduleActions b k).right
        (chainMap (split c w) t) (D.split c v)
  eval (x : J) : obj x false ⟶ underlyingChain (D.dg x)
  intertwinesAlong_eval (x : J) : IntertwinesAlong (groupDiagonal _) (act x false) (α.act x) (chainMap (eval x))
  left_eval (x : J) (v : D.A x) (t : obj x false) :
    chainMap (eval x) ((bimoduleActions x false).left v t) = v * (show D.A x from chainMap (eval x) t)
  right_eval (x : J) (t : obj x false) (v : D.A x) :
    chainMap (eval x) ((bimoduleActions x false).right t v) = (show D.A x from chainMap (eval x) t) * v
  natural_eval {x y : J} {f : x ⟶ y} (hf : Active f) :
    map hf false ≫ eval y = eval x ≫ D.chainDiagram.map hf
  unit_eval {x : J} (he : IsEmpty (Slot x)) : eval x ≫ (D.chainDiagram.unit he).hom = unit he
  split_eval {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    eval x ≫ D.chainDiagram.split c = split c .unmarked ≫ (eval a ⊗ₘ eval b)

attribute [reassoc] KernelSystem.natural_eval KernelSystem.unit_eval KernelSystem.split_eval

namespace KernelSystem

variable {α : D.Action L O}

def Regular (K : KernelSystem α) : Prop :=
  ∀ x, InducedAction (K.act x false) (α.act x) (chainMap (K.eval x))

structure Hom (F K : KernelSystem α) extends doubled :
    ChargedSystem.Doubled.Hom F.toDoubled K.toDoubled where
  bimoduleActions (x : J) (d : Bool) : (F.bimoduleActions x d).Tracks (K.bimoduleActions x d) id id (chainMap (app x d))
  eval (x : J) : app x false ≫ K.eval x = F.eval x

attribute [reassoc] Hom.eval

end KernelSystem

end

end OAI.RepresentationTheory.Graded

/-! Additional conditions for charged coefficients. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

/-- Segal condition at the two charges. -/
structure ChargedSystem.Segal (X : ChargedSystem J) : Prop where
  unmarked_quasiIso {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    CochainMap.QuasiIso (X.split c .unmarked)
  marked {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    Function.Bijective (fun z : Morita.Cohomology (X.obj x true) =>
      ((mapH (X.split c .left)).map z, (mapH (X.split c .right)).map z))

variable {G : Type} [Group G] {L : SlotSystem J}

abbrev SlotSystem.dilationGroup2 (L : SlotSystem J) (S : DilationGroup G) (x : J) :=
  (L.dilationGroup S x).prod (L.dilationGroup S x)

def ChargedSystem.Doubled.CompatibleDilation (S : DilationGroup G)
    (X : ChargedSystem.Doubled L S.O) :
    Prop :=
  ∀ (x : J) (d : Bool), (L.dilationGroup2 S x).CompatibleAction (X.obj x d).cx (X.act x d)

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG MonoidalCategory

namespace ChargedSystem
set_option backward.isDefEq.respectTransparency false

variable {X Y : ChargedSystem J}

open Category
open Functor.OplaxMonoidal hiding δ

section Coat

variable (A : SplitDiagram J Cochain) (X : ChargedSystem J)

private abbrev productObjects (x : J) (d : Bool) := (A.obj x, X.obj x d)

private def productMap {f : x ⟶ y} (hf : Active f) (d : Bool) :
    productObjects A X x d ⟶ productObjects A X y d :=
  ⟨A.map hf, X.map hf d⟩

private def parting {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) :
    productObjects A X x i ⟶ productObjects A X a j ⊗ productObjects A X b k :=
  ⟨A.split c, X.split c w⟩

private def un {x : J} (h : IsEmpty (Slot x)) :
    productObjects A X x false ⟶ 𝟙_ (Cochain × Cochain) :=
  ⟨(A.unit h).hom, X.unit h⟩

private abbrev tensorFunctor := _root_.CategoryTheory.MonoidalCategory.tensor Cochain

def tensorWithDiagram : ChargedSystem J where
  obj x d := tensorFunctor.obj (productObjects A X x d)
  map hf d := tensorFunctor.map (productMap A X hf d)
  unit h := tensorFunctor.map (un A X h) ≫ η tensorFunctor
  split c _ _ _ w := tensorFunctor.map (parting A X c w) ≫ Functor.OplaxMonoidal.δ tensorFunctor _ _
  split_empty {x} h := by
    have := X.split_empty h
    exact inferInstanceAs (Subsingleton (TensorProduct ℂ (A.obj x) (X.obj x true)))
  map_id x d := by
    rw [show productMap A X (.id x) d = 𝟙 _
      from Prod.hom_ext (A.map_id _) (X.map_id ..), tensorFunctor.map_id]
  map_comp hf hg d := by
    rw [show productMap A X (hf.comp hg) d = productMap A X hf d ≫ productMap A X hg d
      from Prod.hom_ext (A.map_comp hf hg) (X.map_comp hf hg d), tensorFunctor.map_comp]
  natural cx cy hf hl hr el er _ _ _ w := by
    rw [assoc, δ_natural, ← tensorFunctor.map_comp_assoc, ← tensorFunctor.map_comp_assoc]
    exact congrArg (fun f => tensorFunctor.map f ≫ _) (Prod.hom_ext
      (A.natural cx cy hf hl hr el er)
      (X.natural cx cy hf hl hr el er w))
  flip c _ _ _ w := by
    rw [show parting A X c.flip w.swap = parting A X c w ≫ (β_ _ _).hom
      from Prod.hom_ext (A.flip c) (X.flip c w), tensorFunctor.map_comp_assoc, tensorFunctor.map_braiding,
      assoc, assoc, Functor.Monoidal.μ_δ, comp_id, assoc]
  cons c eq he d := by
    rw [left_unitality tensorFunctor,
      comp_whiskerRight, assoc, δ_natural_left_assoc, ← tensorFunctor.map_comp_assoc]
    rw [show parting A X c (.nil d) ≫ un A X he ▷ _ = (λ_ _).inv
      from Prod.hom_ext (A.cons c eq he) (X.cons c eq he d)]
  coassoc d e f g p q r _ _ _ _ _ _ wd we wf wg := by
    rw [comp_whiskerRight, assoc, assoc,
      δ_natural_left_assoc, associativity, MonoidalCategory.whiskerLeft_comp,
      assoc, δ_natural_right_assoc]
    simp only [← tensorFunctor.map_comp_assoc]
    exact congrArg (fun h => tensorFunctor.map h ≫ _) (Prod.hom_ext
      (A.coassoc d e f g p q r)
      (X.coassoc d e f g p q r wd we wf wg))

theorem tensorWithDiagram_split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) :
    (tensorWithDiagram A X).split c w = (A.split c ⊗ₘ X.split c w) ≫ tensorδ _ _ _ _ :=
  rfl

end Coat

/-- Specify a new differential, with the same grading. -/
structure ChangeDifferential (X : ChargedSystem J) where
  cx (x : J) (d : Bool) : Complex ℂ (X.obj x d)
  grading (x : J) (d : Bool) : (cx x d).toGrading = (X.obj x d).cx.toGrading
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d) :
    ChainCompatible (cx x d) (cx y d) (chainMap (X.map hf d))
  unit {x : J} (he : IsEmpty (Slot x)) :
    ChainCompatible (cx x false) (𝟙_ Cochain).cx (chainMap (X.unit he))
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) :
    ChainCompatible (cx x i) (tensorCx (cx a j) (cx b k)) (chainMap (X.split c w))

/-- Graded comparison. -/
structure GradedMap (A B : Cochain) where
  f : A →ₗ[ℂ] B
  grade : Graded.PreservesDegree A.cx.toGrading B.cx.toGrading f
  full : Function.Surjective f

namespace GradedMap

variable {A A' B B' C C' D D' : Cochain}

abbrev unit : GradedMap (𝟙_ Cochain) (𝟙_ Cochain) :=
  ⟨LinearMap.id, fun _ _ => id, fun v => ⟨v, rfl⟩⟩

open scoped TensorProduct

def tensor (s : GradedMap A A') (t : GradedMap B B') : GradedMap (A ⊗ B) (A' ⊗ B') where
  f := TensorProduct.map s.f t.f
  grade := by
    change Graded.PreservesDegree (tensorCx A.cx B.cx).toGrading (tensorCx A'.cx B'.cx).toGrading _
    rw [tensorCx_levels, tensorCx_levels]
    exact s.grade.tensor t.grade
  full x := by
    change TensorProduct ℂ A' B' at x
    induction x with
    | add _ _ h h' =>
      obtain ⟨x, rfl⟩ := h
      obtain ⟨y, rfl⟩ := h'
      exact ⟨x+y, map_add _ _ _⟩
    | tmul x y =>
      obtain ⟨x, rfl⟩ := s.full x
      obtain ⟨y, rfl⟩ := t.full y
      exact ⟨x ⊗ₜ[ℂ] y, rfl⟩

variable {s : GradedMap A A'} {t : GradedMap B B'} {u : GradedMap C C'} {v : GradedMap D D'}

def CommutativeSquare (s : GradedMap A A') (t : GradedMap B B') (g : A ⟶ B) (g' : A' ⟶ B') : Prop :=
  ∀ x : A, chainMap g' (s.f x) = t.f (chainMap g x)

namespace CommutativeSquare

variable {f : A ⟶ B} {f' : A' ⟶ B'}

theorem eq {g : A ⟶ B} {g' : A' ⟶ B'} (h : CommutativeSquare s t f f')
    (k : CommutativeSquare s t g g')
    (e : f = g) : f' = g' := by
  refine CochainMap.eq_of_apply_eq fun x => ?_
  obtain ⟨x, rfl⟩ := s.full x
  change chainMap f' _ = chainMap g' _
  rw [h, k, e]

theorem ident (s : GradedMap A A') : CommutativeSquare s s (𝟙 _) (𝟙 _) := fun _ => rfl

theorem comp {g : B ⟶ C} {g' : B' ⟶ C'} (h : CommutativeSquare s t f f')
    (k : CommutativeSquare t u g g') :
    CommutativeSquare s u (f ≫ g) (f' ≫ g') := by
  intro x
  change chainMap g' (chainMap f' (s.f x)) = u.f (chainMap g (chainMap f x))
  rw [h, k]

theorem prod {g : C ⟶ D} {g' : C' ⟶ D'} (h : CommutativeSquare s t f f')
    (k : CommutativeSquare u v g g') :
    CommutativeSquare (s.tensor u) (t.tensor v) (f ⊗ₘ g) (f' ⊗ₘ g') := by
  intro x
  change A ⊗[ℂ] C at x
  change TensorProduct.map (chainMap f') (chainMap g') (TensorProduct.map s.f u.f x) =
    TensorProduct.map t.f v.f (TensorProduct.map (chainMap f) (chainMap g) x)
  induction x with
  | add => simp only [map_add, *]
  | tmul a b => rw [TensorProduct.map_tmul,TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, h, k]

theorem left (h : CommutativeSquare s t f f') (u : GradedMap C C') :
    CommutativeSquare (u.tensor s) (u.tensor t) (C ◁ f) (C' ◁ f') :=
  (ident u).prod h

theorem right (h : CommutativeSquare s t f f') (u : GradedMap C C') :
    CommutativeSquare (s.tensor u) (t.tensor u) (f ▷ C) (f' ▷ C') :=
  h.prod (ident u)

theorem leftUnitor_inv (s : GradedMap A A') :
    CommutativeSquare s (unit.tensor s) (λ_ _).inv (λ_ _).inv := fun x => by rfl

theorem assoc (s : GradedMap A A') (t : GradedMap B B') (u : GradedMap C C') :
    CommutativeSquare ((s.tensor t).tensor u) (s.tensor (t.tensor u))
      (α_ A B C).hom (α_ A' B' C').hom := by
  intro x
  change (A ⊗[ℂ] B) ⊗[ℂ] C at x
  induction x with
  | add => simp only [map_add, *]
  | tmul x y =>
    induction x with
    | add => simp only [TensorProduct.add_tmul,map_add, *]
    | tmul a b => rfl

private theorem pair (s : GradedMap A A') (t : GradedMap B B') (x : A) (y : B) :
    (s.tensor t).f ((product _ _).e x y) = (product _ _).e (s.f x) (t.f y) := rfl

theorem braid (s : GradedMap A A') (t : GradedMap B B') :
    CommutativeSquare (s.tensor t) (t.tensor s) (β_ _ _).hom (β_ _ _).hom := by
  intro x
  change A ⊗[ℂ] B at x
  induction x with
  | add => simp only [map_add, *]
  | tmul a b =>
    change Tensor.symmH A' B' ((s.tensor t).f ((product _ _).e a b)) =
      (t.tensor s).f (Tensor.symmH A B ((product _ _).e a b))
    induction a using A.cx.toGrading.induction with
    | A => simp [*]
    | H i a ha =>
      induction b using B.cx.toGrading.induction with
      | A => simp [*]
      | H j b hb =>
        rw [pair, Tensor.symmH_eq A' B' (s.grade ha) (t.grade hb),
          Tensor.symmH_eq A B ha hb, map_smul, pair]

end CommutativeSquare
end GradedMap
namespace ChangeDifferential
variable (r : ChangeDifferential X)
open GradedMap

abbrev newComplex (x d) := Cochain.bundle (r.cx x d)

def gradedMap (x d) : GradedMap (X.obj x d) (r.newComplex x d) where
  f := LinearMap.id
  grade := by
    change Graded.PreservesDegree _ (r.cx x d).toGrading _
    rw [r.grading]
    exact fun _ _ => id
  full := fun v => ⟨v, rfl⟩

theorem move {f : x ⟶ y} (hf : Active f) (d) :
    CommutativeSquare (r.gradedMap x d) (r.gradedMap y d) (X.map hf d) (r.map hf d).map :=
  fun _ => rfl

theorem leave (h : IsEmpty (Slot x)) :
    CommutativeSquare (r.gradedMap x false) GradedMap.unit (X.unit h) (r.unit h).map :=
  fun _ => rfl

def splitMap {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) :
    r.newComplex x i ⟶ r.newComplex a j ⊗ r.newComplex b k :=
  (r.split c w).map

theorem split_eq {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) :
    CommutativeSquare (r.gradedMap x i) ((r.gradedMap a j).tensor (r.gradedMap b k))
      (X.split c w) (r.splitMap c w) := by
  intro v
  let t : TensorProduct ℂ (X.obj a j) (X.obj b k) := chainMap (X.split c w) v
  change t = TensorProduct.map LinearMap.id LinearMap.id t
  rw [TensorProduct.map_id]; rfl

end ChangeDifferential

def changeDifferential (r : ChangeDifferential X) : ChargedSystem J where
  obj := r.newComplex
  map hf d := (r.map hf d).map
  unit he := (r.unit he).map
  split c _ _ _ w := r.splitMap c w
  split_empty he := X.split_empty he
  map_id x d := by
    have := (r.move (.id x) d).eq (.ident _) (X.map_id x d)
    exact this
  map_comp hf hg d := by
    have := (r.move (hf.comp hg) d).eq
      ((r.move hf d).comp (r.move hg d)) (X.map_comp hf hg d)
    exact this
  natural cx cy hf hl hr el er i j k w := by
    have := ((r.move hf i).comp (r.split_eq cy w)).eq
      ((r.split_eq cx w).comp ((r.move hl j).prod (r.move hr k)))
      (X.natural cx cy hf hl hr el er w)
    exact this
  flip c _ _ _ w := by
    have := (r.split_eq c.flip w.swap).eq ((r.split_eq c w).comp (.braid _ _)) (X.flip c w)
    exact this
  cons c eq he d := by
    have :=
      ((r.split_eq c (.nil d)).comp ((r.leave he).right _)).eq (.leftUnitor_inv _)
        (X.cons c eq he d)
    exact this
  coassoc d e f g s t u _ _ _ _ _ _ wd we wf wg := by
    have := ((r.split_eq f wf).comp (((r.split_eq d wd).right _).comp (.assoc _ _ _))).eq
      ((r.split_eq g wg).comp ((r.split_eq e we).left _))
      (X.coassoc d e f g s t u wd we wf wg)
    exact this

end ChargedSystem

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace TensorInterchange
variable {U V W : Cochain}

theorem comp (f : U ⟶ V) (g : V ⟶ W) (u : U) :
    chainMap (f ≫ g) u = chainMap g (chainMap f u) := rfl

theorem left (f : V ⟶ W) (u : U) (v : V) :
    chainMap (U ◁ f) (u ⊗ₜ[ℂ] v) = u ⊗ₜ[ℂ] chainMap f v := rfl

theorem right (f : U ⟶ V) (u : U) (w : W) :
    chainMap (f ▷ W) (u ⊗ₜ[ℂ] w) = chainMap f u ⊗ₜ[ℂ] w := rfl

theorem assoc (u : U) (v : V) (w : W) :
    chainMap (α_ U V W).hom ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) = u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w) := rfl

theorem assocInv (u : U) (v : V) (w : W) :
    chainMap (α_ U V W).inv (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) = (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w := rfl

theorem signElement_inv {i : Degree} {u : U} (hu : u ∈ U.cx.component i) (v : V) :
    chainMap (β_ V U).inv (u ⊗ₜ[ℂ] v) =
      scale V.cx.toGrading (signElement i) v ⊗ₜ[ℂ] u := by
  induction v using V.cx.toGrading.induction with
  | A => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add, *]
  | H j v hv =>
    rw [scale_signElement hv]
    exact Tensor.symmH_eq U V hu hv

theorem tensorDelta_eq (U V X Y : Cochain) :
    chainMap (tensorδ U V X Y) =
      gradedInterchange (U := U) (Y := Y) X.cx.toGrading V.cx.toGrading := by
  suffices ∀ (u : U) (x : X) (v : V) (y : Y),
      chainMap (tensorδ U V X Y) ((u ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] y)) =
        gradedInterchange X.cx.toGrading V.cx.toGrading ((u ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] y)) by
    apply LinearMap.ext; intro t
    change (U ⊗[ℂ] X) ⊗[ℂ] (V ⊗[ℂ] Y) at t
    induction t with
    | add => simp only [map_add, *]
    | tmul p q =>
      induction p with
      | add => simp only [TensorProduct.add_tmul,map_add, *]
      | tmul u x =>
        induction q with
        | add => simp only [TensorProduct.tmul_add,map_add, *]
        | tmul => apply this
  intro u x v y
  rw [gradedInterchange, TensorProduct.lift.tmul]
  induction x using X.cx.toGrading.induction with
  | A => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,LinearMap.add_apply, *]
  | H i x hx =>
    rw [tensorδ, comp, TensorInterchange.assoc, comp, left, assocInv, comp, left, right,
        signElement_inv hx,
      comp, left, TensorInterchange.assoc, assocInv, tensor_left _ _ hx]
    rfl

end TensorInterchange

namespace ChargedSystem
variable (A : SplitDiagram J Cochain) (X : ChargedSystem J)

theorem tensorWithDiagram_unit_tmul (he : IsEmpty (Slot x)) (u : A.obj x) (v : X.obj x false) :
    chainMap ((tensorWithDiagram A X).unit he) (u ⊗ₜ[ℂ] v) =
      (show ℂ from chainMap (A.unit he).hom u) • chainMap (X.unit he) v := rfl

theorem tensorWithDiagram_split_tmul {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) (u : A.obj x) (v : X.obj x i) :
    chainMap ((tensorWithDiagram A X).split c w) (u ⊗ₜ[ℂ] v) =
      gradedInterchange (A.obj b).cx.toGrading (X.obj a j).cx.toGrading
        (chainMap (A.split c) u ⊗ₜ[ℂ] chainMap (X.split c w) v) := by
  rw [tensorWithDiagram_split, TensorInterchange.comp, TensorInterchange.tensorDelta_eq]
  rfl

end ChargedSystem

end

end OAI.RepresentationTheory.Graded
