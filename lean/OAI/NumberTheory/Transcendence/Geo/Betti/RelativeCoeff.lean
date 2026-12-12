module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCup

/-!
# Relative cohomology with change of coefficients

Wrappers analogous to `CoeffH`. For a ring hom `σ` use
`postH X σ.toSemilinearMap`, `relPostH u σ.toSemilinearMap`
(or the abbreviations `ringH X σ`, `relRingH u σ`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X D Y E : Type} [TopologicalSpace X] [TopologicalSpace D]
  [TopologicalSpace Y] [TopologicalSpace E]
  {i j k : ℤ}
  (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E)) (w : f.comp u = v.comp g)

section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {R S T : Type*} [Ring R] [Ring S] [Ring T]
  {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}
  [Module R A] [Module S B] [Module T C]

def relPostH (φ : A →ₛₗ[σ] B) (i : ℤ) : relCohom A u i →ₛₗ[σ] relCohom B u i :=
  (relPost u φ.toAddMonoidHom).HSemilinear
    (relPost_semilinear u _ σ (fun _ _ => φ.map_smulₛₗ ..)) i

lemma relPostH_apply (φ : A →ₛₗ[σ] B) (x : relCohom A u i) :
    relPostH u φ i x = (relPost u φ.toAddMonoidHom).H i x := rfl

@[simp] lemma relPostH_id (i : ℤ) :
    relPostH u (LinearMap.id : A →ₗ[R] A) i = .id := by
  refine LinearMap.ext fun x => ?_
  change (relPost u (AddMonoidHom.id A)).H i x = _
  rw [relPost_id, Cx.Hom.id_H]
  rfl

@[simp] lemma relPostH_comp [RingHomCompTriple σ τ ρ]
    (ψ : B →ₛₗ[τ] C) (φ : A →ₛₗ[σ] B) (i : ℤ) :
    relPostH u (ψ.comp φ) i = (relPostH u ψ i).comp (relPostH u φ i) := by
  refine LinearMap.ext fun x => ?_
  change (relPost u (ψ.toAddMonoidHom.comp φ.toAddMonoidHom)).H i x = _
  rw [relPost_comp, Cx.Hom.comp_H]
  rfl

@[simp] lemma relPostH_add (φ ψ : A →ₛₗ[σ] B) (i : ℤ) :
    relPostH u (φ+ψ) i = relPostH u φ i + relPostH u ψ i := by
  refine LinearMap.ext fun x => ?_
  change (relPost u (φ.toAddMonoidHom + ψ.toAddMonoidHom)).H i x = _
  rw [relPost_add, Cx.Hom.add_H]
  rfl

@[simp] lemma relPostH_zero (i : ℤ) :
    relPostH u (0 : A →ₛₗ[σ] B) i = 0 := by
  refine LinearMap.ext fun x => ?_
  change (relPost u (0 : A →+ B)).H i x = _
  rw [relPost_zero, Cx.Hom.zero_H]
  rfl

end

lemma relPostH_injective {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {K : Type*} [DivisionRing K] [Module K A] [Module K B]
    {φ : A →ₗ[K] B} (hf : Function.Injective φ) :
    Function.Injective (relPostH u φ i) := by
  obtain ⟨ψ,hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have h := relPostH_comp u ψ φ i
  rw [hψ, relPostH_id] at h
  exact Function.LeftInverse.injective (g := relPostH u ψ i)
    (fun x => LinearMap.congr_fun h.symm x)

section

variable {A B : Type} [Ring A] [Ring B]
  {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} [Module R A] [Module S B]
  (φ : A →ₛₗ[σ] B)

lemma relPostH_relPullH (x : relCohom A v i) :
    relPostH u φ i (relPullH A u v f g w i x) =
      relPullH B u v f g w i (relPostH v φ i x) := by
  simp only [relPostH_apply, relPullH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  rw [relPost_relPull]

lemma relPostH_δH (h : i+1=j) (x : cohom A D i) :
    relPostH u φ j (δH A u h x) = δH B u h (postH D φ i x) :=
  relPost_δ u φ.toAddMonoidHom h x

lemma postH_πH (x : relCohom A u i) :
    postH X φ i (πH A u i x) = πH B u i (relPostH u φ i x) := by
  simp only [postH_apply, πH_apply, relPostH_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H]
  rfl

lemma relPostH_subPull {s : Set X} {t : Set Y} (hf : Set.MapsTo f s t) (x : subH A t i) :
    relPostH (subVal s) φ i (subPull A f hf i x) =
      subPull B f hf i (relPostH (subVal t) φ i x) :=
  relPostH_relPullH ..

lemma relPostH_subEquiv (s : Set X) (hu : Topology.IsEmbedding u)
    (hr : Set.range u = s) (x : subH A s i) :
    relPostH u φ i (subEquiv A u s hu hr i x) =
      subEquiv B u s hu hr i (relPostH (subVal s) φ i x) :=
  relPostH_relPullH ..

end

section

variable {R S : Type} [CommRing R] [CommRing S]

@[simp] abbrev ringH (X : Type) [TopologicalSpace X] (σ : R →+* S) (i : ℤ) :=
  postH X σ.toSemilinearMap i

@[simp] abbrev relRingH (σ : R →+* S) (i : ℤ) :=
  relPostH u σ.toSemilinearMap i

variable (σ : R →+* S)

lemma relPostH_relCupLeftH (h : i+j=k) (x : relCohom R u i) (y : cohom R X j) :
    relPostH u σ.toSemilinearMap k (relCupLeftH h x y) =
      relCupLeftH h (relPostH u σ.toSemilinearMap i x) (postH X σ.toSemilinearMap j y) :=
  relPost_relCupLeftH u σ h x y

lemma relPostH_relCupRightH (h : i+j=k) (x : cohom R X i) (y : relCohom R u j) :
    relPostH u σ.toSemilinearMap k (relCupRightH h x y) =
      relCupRightH h (postH X σ.toSemilinearMap i x) (relPostH u σ.toSemilinearMap j y) :=
  relPost_relCupRightH u σ h x y

end

def relExtendH (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (u : C(D, X)) (i : ℤ) :
    relCohom R u i →ₗ[R] relCohom S u i :=
  relPostH u (Algebra.linearMap R S) i

section

variable {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S]

lemma relExtendH_apply (x : relCohom R u i) :
    relExtendH R S u i x = (relPost u (algebraMap R S).toAddMonoidHom).H i x := rfl

lemma relExtendH_eq (x : relCohom R u i) :
    relExtendH R S u i x = relPostH u (algebraMap R S).toSemilinearMap i x := rfl

lemma extendH_eq (x : cohom R X i) :
    extendH R S X i x = postH X (algebraMap R S).toSemilinearMap i x := rfl

lemma relExtendH_relPullH (x : relCohom R v i) :
    relExtendH R S u i (relPullH R u v f g w i x) =
      relPullH S u v f g w i (relExtendH R S v i x) :=
  relPostH_relPullH _ _ _ _ _ (Algebra.linearMap R S) _

@[simp] lemma relExtendH_self (x : relCohom R u i) : relExtendH R R u i x = x := by
  change (relPost u (AddMonoidHom.id R)).H i x = _
  rw [relPost_id, Cx.Hom.id_H]; rfl

lemma relExtendH_relExtendH (T : Type) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (x : relCohom R u i) :
    relExtendH S T u i (relExtendH R S u i x) = relExtendH R T u i x := by
  simp only [relExtendH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← relPost_comp]
  rw [IsScalarTower.algebraMap_eq R S T]
  rfl

end

lemma relExtendH_injective (K S : Type) [Field K] [CommRing S] [Nontrivial S] [Algebra K S]
    (u : C(D, X)) (i : ℤ) :
    Function.Injective (relExtendH K S u i) :=
  relPostH_injective u (φ := Algebra.linearMap K S) (FaithfulSMul.algebraMap_injective K S)

end OAI.NumberTheory.Transcendence.Betti
