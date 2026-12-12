module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative

/-! # Pullback and LES maps as linear maps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y Z D E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F] {i j : ℤ} (R : Type) [Ring R]

/-- Pullback on singular cohomology. -/
def pullH (f : C(X, Y)) (i : ℤ) : cohom R Y i →ₗ[R] cohom R X i :=
  (pull R f).HLinear (pull_linear R f) i

lemma pullH_apply (f : C(X, Y)) (x : cohom R Y i) :
    pullH R f i x = (pull R f).H i x := rfl

@[simp] lemma pullH_id (i : ℤ) : pullH R (.id X) i = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [pullH_apply, pull_id, Cx.Hom.id_H]
  rfl

@[simp] lemma pullH_comp (f : C(Y, Z)) (g : C(X, Y)) (i : ℤ) :
    pullH R (f.comp g) i = (pullH R g i) ∘ₗ (pullH R f i) := by
  refine LinearMap.ext fun x => ?_
  rw [pullH_apply, pull_comp, Cx.Hom.comp_H]
  rfl

lemma pullH_comp_apply (f : C(Y, Z)) (g : C(X, Y)) (x : cohom R Z i) :
    pullH R (f.comp g) i x = pullH R g i (pullH R f i x) := by rw [pullH_comp]; rfl

@[simp] lemma pullH_constClass (f : C(X, Y)) (a : R) :
    pullH R f 0 (constClass Y a) = constClass X a := pull_constClass f a

lemma pullH_bijective (f : C(X, Y)) (hf : IsHomeomorph f) (i : ℤ) :
    Function.Bijective (pullH R f i) := pull_qiso_of_homeo f hf i

variable (u : C(D, X))

/-- Forgetful map for relative cohomology. -/
def πH (i : ℤ) : relCohom R u i →ₗ[R] cohom R X i :=
  (Cx.fiber.π (pull R u)).HLinear Cx.fiber.linear_π i

lemma πH_apply (x : relCohom R u i) :
    πH R u i x = (Cx.fiber.π (pull R u)).H i x := rfl

/-- Boundary for relative cohomology. -/
def δH (h : i + 1 = j) : cohom R D i →ₗ[R] relCohom R u j where
  __ := Cx.fiber.δ (pull R u) h
  map_smul' := Cx.fiber.δ_smul h

lemma δH_apply (h : i + 1 = j) (x : cohom R D i) :
    δH R u h x = Cx.fiber.δ (pull R u) h x := rfl

lemma exact_πH_pullH (i : ℤ) : Function.Exact (πH R u i) (pullH R u i) :=
  (Cx.fiber.les _).mid i

lemma exact_pullH_δH (h : i + 1 = j) : Function.Exact (pullH R u i) (δH R u h) :=
  (Cx.fiber.les _).right h

lemma exact_δH_πH (h : i + 1 = j) : Function.Exact (δH R u h) (πH R u j) :=
  (Cx.fiber.les _).left h

@[simp] lemma pullH_πH (x : relCohom R u i) : pullH R u i (πH R u i x) = 0 :=
  (exact_πH_pullH R u i).apply_apply_eq_zero x

@[simp] lemma δH_pullH (h : i + 1 = j) (x : cohom R X i) :
    δH R u h (pullH R u i x) = 0 :=
  (exact_pullH_δH R u h).apply_apply_eq_zero x

@[simp] lemma πH_δH (h : i + 1 = j) (x : cohom R D i) : πH R u j (δH R u h x) = 0 :=
  (exact_δH_πH R u h).apply_apply_eq_zero x

variable (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E)) (w : f.comp u = v.comp g)

/-- Pullback on relative cohomology. -/
def relPullH (w : f.comp u = v.comp g) (i : ℤ) :
    relCohom R v i →ₗ[R] relCohom R u i :=
  (relPull R u v f g w).HLinear (relPull_linear R u v f g w) i

lemma relPullH_apply (x : relCohom R v i) :
    relPullH R u v f g w i x = (relPull R u v f g w).H i x := rfl

@[simp] lemma relPullH_id (i : ℤ) :
    relPullH R u u (.id _) (.id _) rfl i = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  erw [relPullH_apply, relPull_id, Cx.Hom.id_H]
  rfl

lemma relPullH_comp (t : C(F, Z)) (f' : C(Y, Z)) (g' : C(E, F))
    (w' : f'.comp v = t.comp g') (i : ℤ) :
    (relPullH R u v f g w i) ∘ₗ (relPullH R v t f' g' w' i) =
      relPullH R u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) i := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, relPullH_apply, relPullH_apply, relPullH_apply,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, relPull_comp]

lemma relPullH_δH (h : i + 1 = j) (x : cohom R E i) :
    relPullH R u v f g w j (δH R v h x) = δH R u h (pullH R g i x) :=
  relPull_δ u v f g w h x

lemma πH_relPullH (x : relCohom R v i) :
    πH R u i (relPullH R u v f g w i x) = pullH R f i (πH R v i x) := by
  rw [πH_apply, relPullH_apply, pullH_apply, πH_apply,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  rfl

lemma relPullH_comp_apply (t : C(F, Z)) (f' : C(Y, Z)) (g' : C(E, F))
    (w' : f'.comp v = t.comp g') (x : relCohom R t i) :
    relPullH R u v f g w i (relPullH R v t f' g' w' i x) =
      relPullH R u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) i x :=
  DFunLike.congr_fun (relPullH_comp R u v f g w t f' g' w' i) x

lemma relPullH_bijective (hf : ∀ i, Function.Bijective (pullH R f i))
    (hg : ∀ i, Function.Bijective (pullH R g i)) (i : ℤ) :
    Function.Bijective (relPullH R u v f g w i) :=
  relPull_qiso u v f g w hf hg i

end OAI.NumberTheory.Transcendence.Betti
