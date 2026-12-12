import OAI.RepresentationTheory.Graded.ChargedSystems
import OAI.RepresentationTheory.Graded.CobarProjection

/-!
Comparison and transfer of group actions on a Koszul complex.
-/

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
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

abbrev SlotSystem.split2 (L : SlotSystem J) (B : SemidirectProduct S R O) (x : J) :=
  (L.split B x).prod (L.split B x)

structure DgAction.RestrictsToBimodule {U : Type} [AddCommGroup U] [Module ℂ U] {D : Complex ℂ U}
    (s : DgAction ((R.prod R).form True) D) (b : BimoduleActions (R.form True) D) : Prop where
  left (a : R.Form True) (k : U) :
    s.action ((DilationGroup.DilationMap.fst R R).formMap id a) k = b.left a k
  right {i} {a : R.Form True} (ha : a ∈ (R.formGrading True).component i) (k : U) :
    s.action ((DilationGroup.DilationMap.snd R R).formMap id a) k =
      b.right (scale D.toGrading (signElement i) k) a

abbrev SlotSystem.exteriorAction (L : SlotSystem J) (B : SemidirectProduct S R O) :=
  (L.formsCommutativeCoefficientsAction B.reductiveAction (.none J)).tensorCoefficients

variable {L : SlotSystem J}

/-- Comparison pairing. -/
structure KoszulComparison (B : SemidirectProduct S R O) (X : ChargedSystem.Doubled L S.O)
    (K : KernelSystem (L.exteriorAction B)) where
  compatibleAction : X.CompatibleDilation S
  action (x : J) (d : Bool) : DgAction ((L.dilationGroup2 R x).form True) (K.obj x d).cx
  matchesDgAction (x : J) (d : Bool) : (action x d).RestrictsToBimodule (K.bimoduleActions x d)
  comparisonMap (x : J) (d : Bool) : X.obj x d →ₗ[ℂ] K.obj x d
  twistingIdentity (x : J) (d : Bool) : (action x d).TwistingIdentity ((L.split2 B x).compatibleAction (compatibleAction x d)) (comparisonMap x d)
  equi (x : J) (d : Bool) :
    ((L.split2 B x).onG (X.act x d)).Intertwines (K.act x d) (comparisonMap x d)
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) (u) :
    comparisonMap y d (chainMap (X.map hf d) u) = chainMap (K.map hf d) (comparisonMap x d u)
  unit {x : J} (he : IsEmpty (Slot x)) (u) :
    chainMap (X.unit he) u = chainMap (K.unit he) (comparisonMap x false u)
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (u) :
    TensorProduct.map (comparisonMap a j) (comparisonMap b k) (chainMap (X.split c w) u) =
      chainMap (K.split c w) (comparisonMap x i u)

variable {B : SemidirectProduct S R O} {X : ChargedSystem.Doubled L S.O}
  {K : KernelSystem (L.exteriorAction B)}

def KoszulComparison.CofreeComparison (v : KoszulComparison B X K) : Prop :=
  ∀ x d, (v.action x d).CofreeComparison ((L.split2 B x).compatibleAction (v.compatibleAction x d))
    (v.comparisonMap x d)

structure KoszulComparison.PreservesEquivalences (v : KoszulComparison B X K) : Prop where
  cofreeComparison : v.CofreeComparison
  segal : K.toChargedSystem.Segal → X.toChargedSystem.Segal
  preserves_quasiIso {x y : J} {f : x ⟶ y} (hf : Active f) (e : Function.Bijective (L.targetSlot hf)) (d : Bool) :
    CochainMap.QuasiIso (K.map hf d) → CochainMap.QuasiIso (X.map hf d)

def HasKoszulResolution (L : SlotSystem J) (B : SemidirectProduct S R O) : Prop :=
  ∀ K : KernelSystem (L.exteriorAction B), ∃ X : ChargedSystem.Doubled L S.O, ∃ v :
    KoszulComparison B X K, v.PreservesEquivalences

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
variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {L : SlotSystem J} {B : SemidirectProduct S R O}
  {X Y : ChargedSystem.Doubled L S.O} {K : KernelSystem (L.exteriorAction B)}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace KoszulFunctor

def transportComplex (W : ChargedSystem J) (obj : J → Bool → Cochain) (h : W.obj = obj) :
    ChargedSystem J where
  obj := obj
  map := h ▸ W.map
  unit := h ▸ W.unit
  split := h ▸ W.split
  split_empty := by subst obj; exact @W.split_empty
  map_id := by subst obj; exact @W.map_id
  map_comp := by subst obj; exact @W.map_comp
  natural := by subst obj; exact @W.natural
  flip := by subst obj; exact @W.flip
  cons := by subst obj; exact @W.cons
  coassoc := by subst obj; exact @W.coassoc

abbrev cochainComplex (B : SemidirectProduct S R O) (fit : X.CompatibleDilation S) (x : J)
    (d : Bool) :=
  Cochain.bundle ((L.split2 B x).fullCE (fit x d))

abbrev groupAction (B : SemidirectProduct S R O) (X : ChargedSystem.Doubled L S.O) (x : J)
    (d : Bool) :=
  (L.split2 B x).diagonalAction (X.act x d)

structure ChargedForms (B : SemidirectProduct S R O) (fit : X.CompatibleDilation S) where
  untwistedSystem : ChargedSystem J
  obj : untwistedSystem.obj = cochainComplex B fit

def ChargedForms.chargedSystem {fit : X.CompatibleDilation S} (d : ChargedForms B fit) :
    ChargedSystem J :=
  transportComplex d.untwistedSystem (cochainComplex B fit) d.obj

abbrev gen (_B : SemidirectProduct S R O) (X : ChargedSystem.Doubled L S.O) (x : J) (d : Bool) :
    X.obj x d →ₗ[ℂ] (L.dilationGroup2 R x).Form True ⊗[ℂ] X.obj x d :=
  TensorProduct.mk ℂ _ _ 1

/- A `KernelSystem` before evaluation. -/
section Frame
variable {D : TensorCoefficients J} {α : D.Action L O}

structure GradedBimodules (α : D.Action L O) (A : ChargedSystem.Doubled L O) where
  equivariantComplex (x : J) (d : Bool) : EquivariantComplex (A.obj x d).cx (A.act x d)
  bimoduleActions (x : J) (d : Bool) : BimoduleActions (D.dg x) (A.obj x d).cx
  bimoduleActions_act (x : J) (d : Bool) (g) :
    (bimoduleActions x d).Tracks (bimoduleActions x d) (α.act x g.1) (α.act x g.2) (A.act x d g)
  bimoduleActions_map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) :
    (bimoduleActions x d).Tracks (bimoduleActions y d) (D.map hf) (D.map hf) (chainMap (A.map hf d))
  left_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (v) (t) :
    chainMap (A.split c w) ((bimoduleActions x i).left v t) =
      tensorPair (D.dg b).toGrading (A.obj a j).cx.toGrading (bimoduleActions a j).left (bimoduleActions b k).left
        (D.split c v) (chainMap (A.split c w) t)
  right_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (t) (v) :
    chainMap (A.split c w) ((bimoduleActions x i).right t v) =
      tensorPair (A.obj b k).cx.toGrading (D.dg a).toGrading (bimoduleActions a j).right (bimoduleActions b k).right
        (chainMap (A.split c w) t) (D.split c v)

def gradedBimodulesOf (K : KernelSystem α) : GradedBimodules α K.toDoubled := {
  equivariantComplex := K.equivariantComplex
  bimoduleActions := K.bimoduleActions
  bimoduleActions_act := K.bimoduleActions_act
  bimoduleActions_map := K.bimoduleActions_map
  left_split := K.left_split
  right_split := K.right_split
}

variable {A E : ChargedSystem.Doubled L O}

structure CompatibleMap (m : GradedBimodules α A) (n : GradedBimodules α E)
    (l : ∀ x d, A.obj x d →ₗ[ℂ] E.obj x d) : Prop where
  chainCompatible (x d) : ChainCompatible (A.obj x d).cx (E.obj x d).cx (l x d)
  bimoduleActions (x d) : (m.bimoduleActions x d).Tracks (n.bimoduleActions x d) id id (l x d)
  natural {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) (u) :
    l y d (chainMap (A.map hf d) u) = chainMap (E.map hf d) (l x d u)
  unit {x : J} (he : IsEmpty (Slot x)) (u) :
    chainMap (E.unit he) (l x false u) = chainMap (A.unit he) u
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (u) :
    chainMap (E.split c w) (l x i u) =
      TensorProduct.map (l a j) (l b k) (chainMap (A.split c w) u)
  equi (x : J) (d : Bool) : (A.act x d).Intertwines (E.act x d) (l x d)

namespace CompatibleMap

variable {m : GradedBimodules α A} {n : GradedBimodules α E} {l : ∀ x d, A.obj x d →ₗ[ℂ] E.obj x d}

def doubled (h : CompatibleMap m n l) : A.Hom E where
  app x d := (h.chainCompatible x d).map
  natural hf d := CochainMap.eq_of_apply_eq (h.natural hf d)
  unit he := CochainMap.eq_of_apply_eq (h.unit he)
  split c _ _ _ w := CochainMap.eq_of_apply_eq (h.split c w)
  equi := h.equi

open Category

variable {K : KernelSystem α} {p : ∀ x d, A.obj x d →ₗ[ℂ] K.obj x d}

def kernelSystem (h : CompatibleMap m (gradedBimodulesOf K) p) : KernelSystem α where
  toDoubled := A
  equivariantComplex := m.equivariantComplex
  bimoduleActions := m.bimoduleActions
  bimoduleActions_act := m.bimoduleActions_act
  bimoduleActions_map := m.bimoduleActions_map
  left_split := m.left_split
  right_split := m.right_split
  eval x := h.doubled.app x false ≫ K.eval x
  intertwinesAlong_eval x g u := by
    change chainMap (K.eval x) (p x false _) = _
    rw [h.equi]
    exact K.intertwinesAlong_eval x g _
  left_eval x v t := by
    change chainMap (K.eval x) (p x false _) = _
    rw [(h.bimoduleActions x false).left]
    exact K.left_eval x v _
  right_eval x v t := by
    change chainMap (K.eval x) (p x false _) = _
    rw [(h.bimoduleActions x false).right]
    exact K.right_eval x _ _
  natural_eval hf := by rw [h.doubled.natural_assoc, K.natural_eval, Category.assoc]
  unit_eval he := by rw [Category.assoc, K.unit_eval, h.doubled.unit]
  split_eval c := by rw [Category.assoc, K.split_eval, h.doubled.split_assoc, tensorHom_comp_tensorHom]

def counit (h : CompatibleMap m (gradedBimodulesOf K) p) : h.kernelSystem.Hom K where
  doubled := h.doubled
  bimoduleActions := h.bimoduleActions
  eval _ := rfl

def shiftGrading {q : ∀ x d, E.obj x d →ₗ[ℂ] K.obj x d}
    (h : CompatibleMap m (gradedBimodulesOf K) p) (j : CompatibleMap n (gradedBimodulesOf K) q)
    (s : CompatibleMap m n l)
    (e : ∀ x d u, q x d (l x d u) = p x d u) :
    h.kernelSystem.Hom j.kernelSystem where
  doubled := s.doubled
  bimoduleActions := s.bimoduleActions
  eval x := CochainMap.eq_of_apply_eq fun u => congrArg (chainMap (K.eval x)) (e x false u)

end CompatibleMap
end Frame

structure ActionOnForms (B : SemidirectProduct S R O) (fit : X.CompatibleDilation S) where
  chargedForms : ChargedForms B fit
  map_gen {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) (u) :
    chainMap (chargedForms.chargedSystem.map hf d) (gen B X x d u) =
      gen B X y d (chainMap (X.map hf d) u)
  split_gen {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (u) :
    chainMap (chargedForms.chargedSystem.split c w) (gen B X x i u) =
      TensorProduct.map (gen B X a j) (gen B X b k) (chainMap (X.split c w) u)
  unit_gen {x : J} (he : IsEmpty (Slot x)) (u) :
    chainMap (chargedForms.chargedSystem.unit he) (gen B X x false u) = chainMap (X.unit he) u
  act_map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) :
    IntertwinesAlong (L.pull2 hf) (groupAction B X x d) (groupAction B X y d) (chainMap (chargedForms.chargedSystem.map hf d))
  act_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (g) (t) :
    chainMap (chargedForms.chargedSystem.split c w) (groupAction B X x i g t) =
      TensorProduct.map (groupAction B X a j (L.part2 c.fst g)) (groupAction B X b k (L.part2 c.snd g))
        (chainMap (chargedForms.chargedSystem.split c w) t)

def ActionOnForms.doubled {fit : X.CompatibleDilation S} (k : ActionOnForms B fit) :
    ChargedSystem.Doubled L O where
  toChargedSystem := k.chargedForms.chargedSystem
  act := groupAction B X
  act_map := k.act_map
  act_split := k.act_split

structure ComparisonData (B : SemidirectProduct S R O) (fit : X.CompatibleDilation S) where
  actionOnForms : ActionOnForms B fit
  gradedBimodules : GradedBimodules (L.exteriorAction B) actionOnForms.doubled
  dgAction (x : J) (d : Bool) : DgAction ((L.dilationGroup2 R x).form True) (actionOnForms.doubled.obj x d).cx
  track (x d) : (dgAction x d).RestrictsToBimodule (gradedBimodules.bimoduleActions x d)
  actOn_tmul (x d a b u) :
    (dgAction x d).action a (b ⊗ₜ[ℂ] u) = (a * b) ⊗ₜ[ℂ] u

end KoszulFunctor

open KoszulFunctor

structure KoszulTransfer (L : SlotSystem J) (B : SemidirectProduct S R O) where
  comparisonData {X : ChargedSystem.Doubled L S.O} (fit : X.CompatibleDilation S) : ComparisonData B fit
  spectral {X : ChargedSystem.Doubled L S.O} {K : KernelSystem (L.exteriorAction B)}
      (v : KoszulComparison B X K) :
    CompatibleMap (comparisonData v.compatibleAction).gradedBimodules (gradedBimodulesOf K)
      (fun x d => (v.action x d).extend (v.comparisonMap x d))
  induced {X Y : ChargedSystem.Doubled L S.O}
      (h : X.CompatibleDilation S) (j : Y.CompatibleDilation S) (f : X.Hom Y) :
    CompatibleMap (comparisonData h).gradedBimodules (comparisonData j).gradedBimodules
      (fun x d => (chainMap (f.app x d)).lTensor _)

abbrev KoszulComparison.gen (_v : KoszulComparison B X K) (x : J) (d : Bool) :
    X.obj x d →ₗ[ℂ] (L.dilationGroup2 R x).Form True ⊗[ℂ] X.obj x d :=
  KoszulFunctor.gen B X x d

namespace KoszulTransfer
variable (r : KoszulTransfer L B) (v : KoszulComparison B X K)

def kernelSystem : KernelSystem (L.exteriorAction B) := (r.spectral v).kernelSystem

def dgAction (x : J) (d : Bool) :
    DgAction ((L.dilationGroup2 R x).form True) ((r.kernelSystem v).obj x d).cx :=
  (r.comparisonData v.compatibleAction).dgAction x d

theorem «matches» (x d) : (r.dgAction v x d).RestrictsToBimodule ((r.kernelSystem v).bimoduleActions x d) :=
  (r.comparisonData v.compatibleAction).track x d

theorem actOn_tmul (x d a b u) :
    (r.dgAction v x d).action a (b ⊗ₜ[ℂ] u) = (a * b) ⊗ₜ[ℂ] u :=
  (r.comparisonData v.compatibleAction).actOn_tmul x d a b u

theorem map_gen {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) (u) :
    chainMap ((r.kernelSystem v).map hf d) (v.gen x d u) =
      v.gen y d (chainMap (X.map hf d) u) :=
  (r.comparisonData v.compatibleAction).actionOnForms.map_gen hf d u

theorem split_gen {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (w : ChargeSplit i j k) (u) :
    chainMap ((r.kernelSystem v).split c w) (v.gen x i u) =
      TensorProduct.map (v.gen a j) (v.gen b k) (chainMap (X.split c w) u) :=
  (r.comparisonData v.compatibleAction).actionOnForms.split_gen c w u

/-- Morphism back to K. -/
def counit : (r.kernelSystem v).Hom K := (r.spectral v).counit

theorem counit_gen (x d u) :
    chainMap ((r.counit v).app x d) (v.gen x d u) = v.comparisonMap x d u :=
  (v.action x d).one _

theorem eval_gen (x u) :
    chainMap ((r.kernelSystem v).eval x) (v.gen x false u) =
      chainMap (K.eval x) (v.comparisonMap x false u) :=
  congrArg (chainMap (K.eval x)) (r.counit_gen v x false u)

/-- Functoriality over K. -/
def shiftGrading (v' : KoszulComparison B Y K) (f : X.Hom Y)
    (hs : v.action = v'.action)
    (e : ∀ x d u, v'.comparisonMap x d (chainMap (f.app x d) u) = v.comparisonMap x d u) :
    (r.kernelSystem v).Hom (r.kernelSystem v') :=
  (r.spectral v).shiftGrading (r.spectral v') (r.induced v.compatibleAction v'.compatibleAction f)
    (fun x d t => by
      change (L.dilationGroup2 R x).Form True ⊗[ℂ] X.obj x d at t
      change (v'.action x d).extend (v'.comparisonMap x d) ((chainMap (f.app x d)).lTensor _ t) =
        (v.action x d).extend (v.comparisonMap x d) t
      induction t with
      | add => simp only [map_add, *]
      | tmul => rw [LinearMap.lTensor_tmul, DgAction.extend_tmul, e, DgAction.extend_tmul, hs])

end KoszulTransfer

theorem KoszulFunctor.twistingIdentity_comp {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
    {ρ : RationalRep R.O U} {σ : RationalRep R.O V}
    {s : DgAction (R.form True) E}
    {l : U →ₗ[ℂ] V} {m : V →ₗ[ℂ] W}
    {fit : R.CompatibleAction C ρ} {fit' : R.CompatibleAction D σ}
    (h : s.TwistingIdentity fit' m) (e : ρ.Intertwines σ l) (link : ChainCompatible C D l) :
    s.TwistingIdentity fit (m ∘ₗ l) where
  grade := h.grade.comp link.grade
  d row := by simp only [LinearMap.comp_apply, link.d]; exact h.d (row.push e)

def KoszulComparison.pre (v : KoszulComparison B X K) (f : Y.Hom X) (fit : Y.CompatibleDilation S) :
    KoszulComparison B Y K where
  compatibleAction := fit
  action := v.action
  matchesDgAction := v.matchesDgAction
  comparisonMap x d := v.comparisonMap x d ∘ₗ chainMap (f.app x d)
  twistingIdentity x d := KoszulFunctor.twistingIdentity_comp (v.twistingIdentity x d)
    (fun _ => f.equi x d _) (chainCompatible_map (f.app x d))
  equi x d g u := by
    change v.comparisonMap x d (chainMap (f.app x d) (Y.act x d _ u)) = _
    rw [f.equi]
    exact v.equi x d g _
  map {x y} _ hf d u := by
    change v.comparisonMap y d (chainMap (Y.map hf d ≫ f.app y d) u) = _
    rw [f.natural]
    exact v.map hf d _
  unit he u := by
    rw [← f.unit he]
    exact v.unit he _
  split {x a b} _ _ c i j k w u := by
    rw [TensorProduct.map_comp]
    change TensorProduct.map _ _ (chainMap
      (Y.split c w ≫ (f.app a j ⊗ₘ f.app b k)) u) = _
    rw [← f.split]
    exact v.split c w _

end

end OAI.RepresentationTheory.Graded
