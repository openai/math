module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativePairing

/-!
# Relative cup products

`relCupLeft u p` and `relCupRight u p` pair relative and absolute
cochains (the name indicates the relative argument).
`relCupLeftH h` and `relCupRightH h` on cohomology with
commutative ring coefficients. See `Cx.Pairing.Maps.relLeft` etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Cx

variable {A B C A' B' C' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {R S : Type} [CommRing R] [CommRing S]
    {i j k i' j' k' ij jk n : ℤ}
    {X D Y E : Type} [TopologicalSpace X] [TopologicalSpace D]
      [TopologicalSpace Y] [TopologicalSpace E]
    (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E)) (w : f.comp u = v.comp g)
    (p : A →+ B →+ C)

abbrev relCupLeft :
    Pairing (relCochain A u) (cochain B X) (relCochain C u) :=
  (cup_pull p u).relLeft

lemma relCupLeft_pull :
    (relCupLeft v p).Maps (relCupLeft u p)
      (relPull A u v f g w) (pull B f) (relPull C u v f g w) :=
  (cup_pull p v).maps_relLeft (cup_pull p u) (cup_pull p f) (cup_pull p g)
    (by rw [← pull_comp, w, pull_comp])
    (by rw [← pull_comp, w, pull_comp])
    (by rw [← pull_comp, w, pull_comp])

lemma relCupLeft_post (q : A' →+ B' →+ C')
    (a : A →+ A') (b : B →+ B') (c : C →+ C')
    (hp : ∀ x y, c (p x y) = q (a x) (b y)) :
    (relCupLeft u p).Maps (relCupLeft u q)
      (relPost u a) (post X b) (relPost u c) :=
  (cup_pull p u).maps_relLeft (cup_pull q u) (cup_post p q a b c hp)
    (cup_post p q a b c hp) rfl rfl rfl

abbrev relCupRight :
    Pairing (cochain A X) (relCochain B u) (relCochain C u) :=
  (cup_pull p u).relRight

lemma relCupRight_pull :
    (relCupRight v p).Maps (relCupRight u p)
      (pull A f) (relPull B u v f g w) (relPull C u v f g w) :=
  (cup_pull p v).maps_relRight (cup_pull p u) (cup_pull p f) (cup_pull p g)
    (by rw [← pull_comp, w, pull_comp])
    (by rw [← pull_comp, w, pull_comp])
    (by rw [← pull_comp, w, pull_comp])

lemma relCupRight_post (q : A' →+ B' →+ C')
    (a : A →+ A') (b : B →+ B') (c : C →+ C')
    (hp : ∀ x y, c (p x y) = q (a x) (b y)) :
    (relCupRight u p).Maps (relCupRight u q)
      (post X a) (relPost u b) (relPost u c) :=
  (cup_pull p u).maps_relRight (cup_pull q u) (cup_post p q a b c hp)
    (cup_post p q a b c hp) rfl rfl rfl

section

abbrev relCupLeftMul (R : Type) [Ring R] :=
  relCupLeft u (AddMonoidHom.mul : R →+ R →+ R)

lemma relCupLeftMul_bilinear : (relCupLeftMul u R).Bilinear R :=
  (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).bilinear_relLeft
    cupMul_bilinear cupMul_bilinear

variable {u}

def relCupLeftH (h : i+j=k) :
    relCohom R u i →ₗ[R] cohom R X j →ₗ[R] relCohom R u k :=
  (relCupLeftMul u R).HLinear (relCupLeftMul_bilinear u) h

variable (h : i+j=k)
  (x : relCohom R u i) (y : cohom R X j)

lemma relCupLeftH_apply :
    relCupLeftH h x y = (relCupLeftMul u R).H h x y := rfl

@[simp] lemma πH_relCupLeftH :
    πH R u k (relCupLeftH h x y) = cupH h (πH R u i x) y := by
  have m := cup_pull (AddMonoidHom.mul : R →+ R →+ R) u
  have e := m.relLeft_π.H h x y
  rw [Hom.id_H] at e
  exact e

end

section

abbrev relCupRightMul (R : Type) [Ring R] :=
  relCupRight u (AddMonoidHom.mul : R →+ R →+ R)

lemma relCupRightMul_bilinear : (relCupRightMul u R).Bilinear R :=
  (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).bilinear_relRight
    cupMul_bilinear cupMul_bilinear

variable {u}

def relCupRightH (h : i+j=k) :
    cohom R X i →ₗ[R] relCohom R u j →ₗ[R] relCohom R u k :=
  (relCupRightMul u R).HLinear (relCupRightMul_bilinear u) h

variable (h : i+j=k)
  (x : cohom R X i) (y : relCohom R u j)

lemma relCupRightH_apply :
    relCupRightH h x y = (relCupRightMul u R).H h x y := rfl

@[simp] lemma πH_relCupRightH :
    πH R u k (relCupRightH h x y) = cupH h x (πH R u j y) := by
  have m := cup_pull (AddMonoidHom.mul : R →+ R →+ R) u
  have e := m.relRight_π.H h x y
  rw [Hom.id_H] at e
  exact e

end

@[simp] lemma relPullH_relCupLeftH (h : i+j=k)
    (x : relCohom R v i) (y : cohom R Y j) :
    relPullH R u v f g w k (relCupLeftH h x y) =
      relCupLeftH h (relPullH R u v f g w i x) (pullH R f j y) :=
  (relCupLeft_pull u v f g w (AddMonoidHom.mul : R →+ R →+ R)).H h x y

lemma relPost_relCupLeftH (φ : R →+* S) (h : i+j=k)
    (x : relCohom R u i) (y : cohom R X j) :
    (relPost u φ.toAddMonoidHom).H k (relCupLeftH h x y) =
      relCupLeftH h ((relPost u φ.toAddMonoidHom).H i x)
        ((post X φ.toAddMonoidHom).H j y) :=
  (relCupLeft_post u (AddMonoidHom.mul : R →+ R →+ R)
    (AddMonoidHom.mul : S →+ S →+ S) φ.toAddMonoidHom
    φ.toAddMonoidHom φ.toAddMonoidHom (map_mul φ)).H h x y

@[simp] lemma relPullH_relCupRightH (h : i+j=k)
    (x : cohom R Y i) (y : relCohom R v j) :
    relPullH R u v f g w k (relCupRightH h x y) =
      relCupRightH h (pullH R f i x) (relPullH R u v f g w j y) :=
  (relCupRight_pull u v f g w (AddMonoidHom.mul : R →+ R →+ R)).H h x y

lemma relPost_relCupRightH (φ : R →+* S) (h : i+j=k)
    (x : cohom R X i) (y : relCohom R u j) :
    (relPost u φ.toAddMonoidHom).H k (relCupRightH h x y) =
      relCupRightH h ((post X φ.toAddMonoidHom).H i x)
        ((relPost u φ.toAddMonoidHom).H j y) :=
  (relCupRight_post u (AddMonoidHom.mul : R →+ R →+ R)
    (AddMonoidHom.mul : S →+ S →+ S) φ.toAddMonoidHom
    φ.toAddMonoidHom φ.toAddMonoidHom (map_mul φ)).H h x y

lemma relCupLeftH_δH (hi : i+1=i') (hk : k+1=k') (h : i+j=k)
    (x : cohom R D i) (y : cohom R X j) :
    relCupLeftH (show i'+j=k' by omega) (δH R u hi x) y =
      δH R u hk (cupH h x (pullH R u j y)) :=
  (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).relLeft_δ hi hk h x y

lemma relCupRightH_δH (hj : j+1=j') (hk : k+1=k') (h : i+j=k)
    (x : cohom R X i) (y : cohom R D j) :
    relCupRightH (show i+j'=k' by omega) x (δH R u hj y) =
      sign i • δH R u hk (cupH h (pullH R u i x) y) :=
  (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).relRight_δ hj hk h x y

variable {u}

lemma relCupH_switch (h : i+j=k) (x : relCohom R u i) (y : relCohom R u j) :
    relCupLeftH h x (πH R u j y) = relCupRightH h (πH R u i x) y :=
  (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).switch_H h x y

lemma relCupLeftH_one (x : relCohom R u i) :
    relCupLeftH (add_zero i) x (constClass X 1) = x := by
  rw [← cl_aug]
  exact (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).relLeft_H_mul_one
    cupMul_dga cupMul_dga x

@[simp] lemma relCupLeftH_constClass (x : relCohom R u i) (a : R) :
    relCupLeftH (add_zero i) x (constClass X a) = a • x := by
  rw [show constClass X a = a • constClass X 1 by simp [← constClass_smul],
    map_smul, relCupLeftH_one]

lemma relCupRightH_one (x : relCohom R u i) :
    relCupRightH (zero_add i) (constClass X 1) x = x := by
  rw [← cl_aug]
  exact (cup_pull (AddMonoidHom.mul : R →+ R →+ R) u).relRight_H_one_mul
    cupMul_dga cupMul_dga x

@[simp] lemma relCupRightH_constClass (x : relCohom R u i) (a : R) :
    relCupRightH (zero_add i) (constClass X a) x = a • x := by
  rw [show constClass X a = a • constClass X 1 by simp [← constClass_smul],
    map_smul, LinearMap.smul_apply, relCupRightH_one]

variable (h : i+j=ij) (r : j+k=jk) (s : ij+k=n)

lemma relCupH_assoc_left (x : relCohom R u i) (y : cohom R X j) (z : cohom R X k) :
    relCupLeftH s (relCupLeftH h x y) z = relCupLeftH (by omega) x (cupH r y z) := by
  have m := cup_pull (AddMonoidHom.mul : R →+ R →+ R) u
  exact (m.assoc_left m m m cupMul_dga.assoc cupMul_dga.assoc).H h r s x y z

lemma relCupH_assoc_mid (x : cohom R X i) (y : relCohom R u j) (z : cohom R X k) :
    relCupLeftH s (relCupRightH h x y) z = relCupRightH (by omega) x (relCupLeftH r y z) := by
  have m := cup_pull (AddMonoidHom.mul : R →+ R →+ R) u
  exact (m.assoc_mid m m m cupMul_dga.assoc cupMul_dga.assoc).H h r s x y z

lemma relCupH_assoc_right (x : cohom R X i) (y : cohom R X j) (z : relCohom R u k) :
    relCupRightH s (cupH h x y) z = relCupRightH (by omega) x (relCupRightH r y z) := by
  have m := cup_pull (AddMonoidHom.mul : R →+ R →+ R) u
  exact (m.assoc_right m m m cupMul_dga.assoc cupMul_dga.assoc).H h r s x y z

end OAI.NumberTheory.Transcendence.Betti
