module

public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cross

/-!
# External product for a pair and a space

`relExtCupLeft` for (relative × absolute); `relExtCupRight` for
(absolute × relative). These pairings are constructed on fibers
from the ordinary external product. On cohomology they are
computed by pulling back to the product and taking relative cup
product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Cx

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {R : Type} [CommRing R]
  {i j k i' j' k' : ℤ}
  {X D Y E X' D' Y' E' : Type}
  [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace X'] [TopologicalSpace D'] [TopologicalSpace Y'] [TopologicalSpace E']

local notation "M" => (AddMonoidHom.mul : R →+ R →+ R)

/-! ## Left -/

section

def relExtCupLeft (u : C(D, X)) (Y : Type) [TopologicalSpace Y] (p : A →+ B →+ C) :
    Pairing (relCochain A u) (cochain B Y)
      (relCochain C (u.prodMap (.id Y))) :=
  (extCup_pull p u (.id Y)).relLeft

abbrev relExtCupLeftMul (u : C(D, X)) (Y : Type) [TopologicalSpace Y]
    (R : Type) [Ring R] :=
  relExtCupLeft u Y (AddMonoidHom.mul : R →+ R →+ R)

variable (u : C(D, X)) (u' : C(D', X'))

lemma relExtCupLeftMul_bilinear : (relExtCupLeftMul u Y R).Bilinear R :=
  (extCup_pull M u (.id Y)).bilinear_relLeft extCupMul_bilinear extCupMul_bilinear

variable (f : C(X', X)) (f' : C(D', D)) (hf : f.comp u' = u.comp f') (p : A →+ B →+ C)

include hf in
lemma relLeft_prodMap (g : C(Y', Y)) :
    (f.prodMap g).comp (u'.prodMap (.id Y')) =
      (u.prodMap (.id Y)).comp (f'.prodMap g) := by
  ext z
  · exact DFunLike.congr_fun hf z.1
  · rfl

lemma relExtCupLeft_pull (g : C(Y', Y)) :
    (relExtCupLeft u Y p).Maps (relExtCupLeft u' Y' p)
      (relPull A _ _ f f' hf) (pull B g)
      (relPull C _ _ _ _ (relLeft_prodMap u u' f f' hf g)) :=
  (extCup_pull p u (.id Y)).maps_relLeft (extCup_pull p u' (.id Y'))
    (extCup_pull p f g) (extCup_pull p f' g)
    (by rw [← pull_comp, hf, pull_comp]) (by simp)
    (by rw [← pull_comp, relLeft_prodMap u u' f f' hf g, pull_comp])

include hf in
lemma relLeft_prodMk (g : C(X', Y)) :
    (f.prodMk g).comp u' = (u.prodMap (.id Y)).comp (f'.prodMk (g.comp u')) := by
  ext z
  · exact DFunLike.congr_fun hf z
  · rfl

lemma relExtCupLeft_prodMk (g : C(X', Y)) :
    (relExtCupLeft u Y p).Maps (relCupLeft u' p)
      (relPull A _ _ f f' hf) (pull B g)
      (relPull C _ _ _ _ (relLeft_prodMk u u' f f' hf g)) :=
  (extCup_pull p u (.id Y)).maps_relLeft (cup_pull p u')
    (extCup_prodMk p f g) (extCup_prodMk p f' (g.comp u'))
    (by rw [← pull_comp, hf, pull_comp]) (by simp)
    (by rw [← pull_comp, relLeft_prodMk u u' f f' hf g, pull_comp])

lemma relExtCupLeft_eq :
    relExtCupLeft u Y p =
      (relCupLeft (u.prodMap (.id Y)) p).pre
        (relPull A _ _ .fst .fst rfl) (pull B .snd) := by
  have t := (Pairing.maps_iff ..).mp
    (relExtCupLeft_prodMk u (u.prodMap (.id Y)) .fst .fst rfl p .snd)
  change (relExtCupLeft u Y p).post (relPull C _ _ (.id _) (.id _) rfl) = _ at t
  rw [relPull_id] at t
  exact t

variable {u}

def relExtCupLeftH (h : i+j=k) :
    relCohom R u i →ₗ[R] cohom R Y j →ₗ[R] relCohom R (u.prodMap (.id Y)) k :=
  (relExtCupLeftMul u Y R).HLinear (relExtCupLeftMul_bilinear u) h

variable (h : i+j=k) (x : relCohom R u i) (y : cohom R Y j)

lemma relExtCupLeftH_apply :
    relExtCupLeftH h x y = (relExtCupLeftMul u Y R).H h x y := rfl

lemma relExtCupLeftH_eq :
    relExtCupLeftH h x y =
      relCupLeftH h (relPullH R (u.prodMap (.id Y)) _ .fst .fst rfl i x)
        (pullH R .snd j y) := by
  rw [relExtCupLeftH_apply, relExtCupLeftMul, relExtCupLeft_eq, Pairing.pre_H_apply]
  rfl

@[simp] lemma πH_relExtCupLeftH :
    πH R _ k (relExtCupLeftH h x y) = extCupH h (πH R u i x) y := by
  have t := (extCup_pull M u (.id Y)).relLeft_π.H h x y
  rw [Hom.id_H] at t
  exact t

variable (u)

lemma relExtCupLeftH_δH (hi : i+1=i') (hk : k+1=k') (x : cohom R D i) :
    relExtCupLeftH (show i'+j=k' by omega) (δH R u hi x) y =
      δH R _ hk (extCupH h x y) := by
  have t := (extCup_pull M u (.id Y)).relLeft_δ hi hk h x y
  rw [show (pull R (.id Y)).H j y = y by simp] at t
  exact t

end

/-! ## Right -/

section

def relExtCupRight (X : Type) [TopologicalSpace X] (v : C(E, Y)) (p : A →+ B →+ C) :
    Pairing (cochain A X) (relCochain B v)
      (relCochain C ((ContinuousMap.id X).prodMap v)) :=
  (extCup_pull p (.id X) v).relRight

abbrev relExtCupRightMul (X : Type) [TopologicalSpace X] (v : C(E, Y))
    (R : Type) [Ring R] :=
  relExtCupRight X v (AddMonoidHom.mul : R →+ R →+ R)

variable (v : C(E, Y)) (v' : C(E', Y'))

lemma relExtCupRightMul_bilinear : (relExtCupRightMul X v R).Bilinear R :=
  (extCup_pull M (.id X) v).bilinear_relRight extCupMul_bilinear extCupMul_bilinear

variable (g : C(Y', Y)) (g' : C(E', E)) (hg : g.comp v' = v.comp g') (p : A →+ B →+ C)

include hg in
lemma relRight_prodMap (f : C(X', X)) :
    (f.prodMap g).comp ((ContinuousMap.id X').prodMap v') =
      ((ContinuousMap.id X).prodMap v).comp (f.prodMap g') := by
  ext z
  · rfl
  · exact DFunLike.congr_fun hg z.2

lemma relExtCupRight_pull (f : C(X', X)) :
    (relExtCupRight X v p).Maps (relExtCupRight X' v' p)
      (pull A f) (relPull B _ _ g g' hg)
      (relPull C _ _ _ _ (relRight_prodMap v v' g g' hg f)) :=
  (extCup_pull p (.id X) v).maps_relRight (extCup_pull p (.id X') v')
    (extCup_pull p f g) (extCup_pull p f g')
    (by simp) (by rw [← pull_comp, hg, pull_comp])
    (by rw [← pull_comp, relRight_prodMap v v' g g' hg f, pull_comp])

include hg in
lemma relRight_prodMk (f : C(Y', X)) :
    (f.prodMk g).comp v' =
      ((ContinuousMap.id X).prodMap v).comp ((f.comp v').prodMk g') := by
  ext z
  · rfl
  · exact DFunLike.congr_fun hg z

lemma relExtCupRight_prodMk (f : C(Y', X)) :
    (relExtCupRight X v p).Maps (relCupRight v' p)
      (pull A f) (relPull B _ _ g g' hg)
      (relPull C _ _ _ _ (relRight_prodMk v v' g g' hg f)) :=
  (extCup_pull p (.id X) v).maps_relRight (cup_pull p v')
    (extCup_prodMk p f g) (extCup_prodMk p (f.comp v') g')
    (by simp) (by rw [← pull_comp, hg, pull_comp])
    (by rw [← pull_comp, relRight_prodMk v v' g g' hg f, pull_comp])

lemma relExtCupRight_eq :
    relExtCupRight X v p =
      (relCupRight ((ContinuousMap.id X).prodMap v) p).pre
        (pull A .fst) (relPull B _ _ .snd .snd rfl) := by
  have t := (Pairing.maps_iff ..).mp
    (relExtCupRight_prodMk v ((ContinuousMap.id X).prodMap v) .snd .snd rfl p .fst)
  change (relExtCupRight X v p).post (relPull C _ _ (.id _) (.id _) rfl) = _ at t
  rw [relPull_id] at t
  exact t

variable {v}

def relExtCupRightH (h : i+j=k) :
    cohom R X i →ₗ[R] relCohom R v j →ₗ[R] relCohom R ((ContinuousMap.id X).prodMap v) k :=
  (relExtCupRightMul X v R).HLinear (relExtCupRightMul_bilinear v) h

variable (h : i+j=k) (x : cohom R X i) (y : relCohom R v j)

lemma relExtCupRightH_apply :
    relExtCupRightH h x y = (relExtCupRightMul X v R).H h x y := rfl

lemma relExtCupRightH_eq :
    relExtCupRightH h x y =
      relCupRightH h (pullH R .fst i x)
        (relPullH R ((ContinuousMap.id X).prodMap v) _ .snd .snd rfl j y) := by
  rw [relExtCupRightH_apply, relExtCupRightMul, relExtCupRight_eq, Pairing.pre_H_apply]
  rfl

@[simp] lemma πH_relExtCupRightH :
    πH R _ k (relExtCupRightH h x y) = extCupH h x (πH R v j y) := by
  have t := (extCup_pull M (.id X) v).relRight_π.H h x y
  rw [Hom.id_H] at t
  exact t

variable (v)

lemma relExtCupRightH_δH (hj : j+1=j') (hk : k+1=k') (y : cohom R E j) :
    relExtCupRightH (show i+j'=k' by omega) x (δH R v hj y) =
      sign i • δH R _ hk (extCupH h x y) := by
  have t := (extCup_pull M (.id X) v).relRight_δ hj hk h x y
  rw [show (pull R (.id X)).H i x = x by simp] at t
  exact t

end

/-! ## Coefficients -/

variable {A' B' C' : Type} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (p : A →+ B →+ C) (q : A' →+ B' →+ C')
    (a : A →+ A') (b : B →+ B') (c : C →+ C')
    (hp : ∀ x y, c (p x y) = q (a x) (b y))
include hp

lemma extCup_post :
    (extCup X Y p).Maps (extCup X Y q)
      (post X a) (post Y b) (post (X × Y) c) :=
  ((viaCup_post p (CategoryTheory.Functor.id TopCat) q a b c hp).cross (.of X) (.of Y))

lemma relExtCupLeft_post (u : C(D, X)) :
    (relExtCupLeft u Y p).Maps (relExtCupLeft u Y q)
      (relPost _ a) (post Y b) (relPost _ c) :=
  (extCup_pull p u (.id Y)).maps_relLeft (extCup_pull q u (.id Y))
    (extCup_post p q a b c hp) (extCup_post p q a b c hp) rfl rfl rfl

lemma relExtCupRight_post (v : C(E, Y)) :
    (relExtCupRight X v p).Maps (relExtCupRight X v q)
      (post X a) (relPost _ b) (relPost _ c) :=
  (extCup_pull p (.id X) v).maps_relRight (extCup_pull q (.id X) v)
    (extCup_post p q a b c hp) (extCup_post p q a b c hp) rfl rfl rfl

end OAI.NumberTheory.Transcendence.Betti
