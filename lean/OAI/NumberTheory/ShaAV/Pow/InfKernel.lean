module

public import OAI.NumberTheory.ShaAV.Pow.Affine
public import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Division in the infinitesimal kernel

For a surjection `R → S` with square-zero kernel, integral multiplication on the
kernel of `A(R) → A(S)` is bijective for every positive integer. We are in
characteristic zero (over a field).

This can be seen by identifying the kernel with invariant tangent vectors with
coefficients in the square-zero ideal. Here we use a shortcut that avoids needing
differential geometry. Given a list of `n` elements in the kernel, there is a unique
point joining them on the `n`-fold fibre product of the rings `R` over `S` (all points
are in one affine open, so this is straightforward). But there is also a symmetric
averaging homomorphism from this fibre product to `R`: the arithmetic mean, which is
multiplicative here since deviations from the mean multiply to zero. Thus we can
average lists from the kernel, in an additive way that is symmetric and takes
constant lists to the corresponding element. Taking the list with an element `x`
in just one slot gives an `n`-division of `x`; additivity also implies uniqueness.
-/

@[expose] public section

noncomputable section

namespace SAV.Infinitesimal

open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace Join

variable (φ : R →ₐ[k] S)

/-- Fibre product of copies of `R` over `S`. -/
def carrierAlg (ι : Type) : Subalgebra k (ι → R) where
  carrier := {x | ∀ i j, φ (x i) = φ (x j)}
  add_mem' {x y} hx hy i j := by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hx i j, hy i j]
  mul_mem' {x y} hx hy i j := by rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, hx i j, hy i j]
  algebraMap_mem' _ _ _ := rfl

variable {ι : Type}

def Joined (ι : Type) : Type := carrierAlg φ ι

instance : CommRing (Joined φ ι) := by unfold Joined; infer_instance
instance : Algebra k (Joined φ ι) := show Algebra k (carrierAlg φ ι) from inferInstance

def pr (i : ι) : Joined φ ι →ₐ[k] R where
  toFun x := x.1 i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma ext {x y : Joined φ ι} (h : ∀ i, pr φ i x = pr φ i y) : x = y :=
  Subtype.ext (funext h)

lemma agree (x : Joined φ ι) (i j : ι) : φ (pr φ i x) = φ (pr φ j x) :=
  x.2 i j

def diag (ι : Type) : R →ₐ[k] Joined φ ι where
  toFun x := ⟨fun _ => x, fun _ _ => rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def perm (e : Equiv.Perm ι) : Joined φ ι →ₐ[k] Joined φ ι where
  toFun x := ⟨fun i => x.1 (e i), fun _ _ => x.2 _ _⟩

  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable (h₂ : RingHom.ker φ ^ 2 = ⊥)
include h₂

private lemma mul_zero {x y : R} (hx : φ x = 0) (hy : φ y = 0) : x * y = 0 := by
  change x * y ∈ (⊥ : Ideal R)
  rw [← h₂, sq]
  exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)

lemma spec_pr_surj (i : ι) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (pr φ i).toRingHom)) := by
  apply spec_surjective _ (fun x => ⟨diag φ ι x, rfl⟩)
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  change pr φ i x = 0 at hx
  change pr φ i y = 0 at hy
  change x * y = 0
  apply ext φ
  intro j
  rw [map_mul, map_zero]
  exact mul_zero φ h₂ (by rw [agree φ x j i, hx, map_zero])
    (by rw [agree φ y j i, hy, map_zero])

omit h₂

section Average
variable [Fintype ι]

def mean (x : Joined φ ι) : R :=
  (Fintype.card ι : k)⁻¹ • ∑ i, pr φ i x

variable [CharZero k] [Nonempty ι]

private lemma cancel {M : Type} [AddCommMonoid M] [Module k M] (x : M) :
    (Fintype.card ι : k)⁻¹ • ∑ _i : ι, x = x := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma mean_diag (x : R) : mean φ (diag φ ι x) = x :=
  cancel x

lemma map_mean (i : ι) (x : Joined φ ι) : φ (mean φ x) = φ (pr φ i x) := by
  rw [mean, map_smul, map_sum,
    Finset.sum_congr rfl (fun j _ => agree φ x j i), cancel]

include h₂
lemma mean_mul (x y : Joined φ ι) :
    mean φ (x * y) = mean φ x * mean φ y := by
  have line (i) : pr φ i (x * y) =
      pr φ i x * mean φ y + mean φ x * pr φ i y - mean φ x * mean φ y := by
    have h := mul_zero φ h₂ (x := pr φ i x - mean φ x) (y := pr φ i y - mean φ y)
      (by rw [map_sub, map_mean φ i, sub_self]) (by rw [map_sub, map_mean φ i, sub_self])
    rw [map_mul]
    linear_combination h

  rw [mean, Finset.sum_congr rfl (fun i _ => line i), Finset.sum_sub_distrib,
    smul_sub, cancel, Finset.sum_add_distrib, smul_add,
    ← Finset.sum_mul, ← Finset.mul_sum, ← smul_mul_assoc, ← mul_smul_comm]
  change mean φ x * mean φ y + mean φ x * mean φ y - _ = _
  abel

/-- The arithmetic mean as a ring map out of the fibre product. -/
def av (h₂ : RingHom.ker φ ^ 2 = ⊥) : Joined φ ι →ₐ[k] R where
  toFun := mean φ
  map_zero' := mean_diag φ 0
  map_one' := mean_diag φ 1
  map_add' x y := by simp only [mean, map_add, Finset.sum_add_distrib, smul_add]
  map_mul' := mean_mul φ h₂
  commutes' x := mean_diag φ (algebraMap _ _ x)

lemma av_perm (e : Equiv.Perm ι) : (av φ h₂).comp (perm φ e) = av φ h₂ := by
  apply AlgHom.ext
  intro x
  exact congrArg ((Fintype.card ι : k)⁻¹ • ·) (Equiv.sum_comp e fun i => pr φ i x)

end Average

section Glue

abbrev ιpr (i : ι) : Spec (.of R) ⟶ Spec (.of (Joined φ ι)) :=
  Spec.map (CommRingCat.ofHom (pr φ i).toRingHom)

abbrev ιφ : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom φ.toRingHom)

variable {X : Scheme.{0}} {U : X.Opens}

include h₂ in
lemma glue_ext (hU : IsAffineOpen U)
    {P Q : Spec (.of (Joined φ ι)) ⟶ X}
    (h : ∀ i : ι, ιpr φ i ≫ P = ιpr φ i ≫ Q)
    (i : ι) (hP : ∀ x, (ιpr φ i ≫ P) x ∈ U) :
    P = Q := by
  obtain ⟨p, rfl⟩ := affine_exists hU P <| by
    rintro x; obtain ⟨x, rfl⟩ := spec_pr_surj φ h₂ i x; exact hP x
  rw [h] at hP
  obtain ⟨q, rfl⟩ := affine_exists hU Q <| by
    rintro x; obtain ⟨x, rfl⟩ := spec_pr_surj φ h₂ i x; exact hP x
  apply congrArg (affine hU)
  ext x
  apply ext φ
  intro j
  specialize h j
  rw [ιpr, pre_affine, pre_affine] at h
  have e := affine_injective _ h
  exact congr($(e).hom x)

lemma glue_exists (hU : IsAffineOpen U) (P : ι → (Spec (.of R) ⟶ X))
    (hP : ∀ i x, P i x ∈ U)
    (h : ∀ i j, ιφ φ ≫ P i = ιφ φ ≫ P j) :
    ∃ Q : Spec (.of (Joined φ ι)) ⟶ X, ∀ i, ιpr φ i ≫ Q = P i := by
  choose p hp using fun i => affine_exists hU (P i) (hP i)
  let q : Γ(X, U) →+* Joined φ ι := {
    toFun x := ⟨fun i => (p i).hom x, by
      intro i j
      specialize h i j
      rw [← hp i, ← hp j, ιφ, pre_affine, pre_affine] at h
      have e := affine_injective _ h
      exact congr($(e).hom x)⟩
    map_zero' := ext φ (fun i => (p i).hom.map_zero)
    map_one' := ext φ (fun i => (p i).hom.map_one)
    map_add' x y := ext φ (fun i => (p i).hom.map_add x y)
    map_mul' x y := ext φ (fun i => (p i).hom.map_mul x y) }
  refine ⟨affine hU (CommRingCat.ofHom q), fun i => ?_⟩
  rw [ιpr, pre_affine, ← hp i]
  congr 1

end Glue

end Join

open Join

variable (A : AbVar k)

/-- Underlying morphism of a point. -/
abbrev underlying (P : A.Point R) : Spec (.of R) ⟶ A.sch.left :=
  (Additive.toMul P).left

lemma underlying_inj :
    Function.Injective (underlying A (R := R)) := by
  intro P Q h
  apply Additive.toMul.injective
  ext1
  exact h

variable (φ : R →ₐ[k] S) (hs : Function.Surjective φ)
  (h₂ : RingHom.ker φ ^ 2 = ⊥)

lemma underlying_map (P : A.Point R) :
    underlying A (A.map φ P) = ιφ φ ≫ underlying A P := rfl

include hs h₂

private lemma chart_kernel :
    ∃ U : A.sch.left.Opens, IsAffineOpen U ∧
      ∀ P : A.Point R, A.map φ P = 0 → ∀ x, underlying A P x ∈ U := by
  let x : Spec (.of k) := IsLocalRing.closedPoint k
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    A.sch.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (underlying A 0 x)) isOpen_univ
  refine ⟨U, hU, fun P hP z => ?_⟩
  obtain ⟨y, rfl⟩ := spec_surjective (CommRingCat.ofHom φ.toRingHom) hs h₂ z
  change underlying A (A.map φ P) y ∈ U
  rw [hP, ← map_zero (A.map (Algebra.ofId k S))]
  change underlying A 0 (ιφ (Algebra.ofId k S) y) ∈ U
  rw [show ιφ (Algebra.ofId k S) y = x by exact Subsingleton.elim ..]
  exact hx

variable {ι : Type} [Nonempty ι]

lemma kernel_glue
    (P : ι → A.Point R) (hP : ∀ i, A.map φ (P i) = 0) :
    ∃! Q : A.Point (Join.Joined φ ι), ∀ i : ι, A.map (pr φ i) Q = P i := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨U, hU, h⟩ := chart_kernel A φ hs h₂
  obtain ⟨q, hq⟩ := glue_exists φ hU (fun i => underlying A (P i))
    (fun i => h _ (hP i)) (fun i l => by rw [← underlying_map, ← underlying_map, hP, hP])
  have hqk : q ≫ A.sch.hom = (spec k (Join.Joined φ ι)).hom := by
    apply glue_ext φ h₂ (isAffineOpen_top _) _ j (fun _ => trivial)
    intro i
    rw [← Category.assoc, hq]
    exact (Additive.toMul (P i)).w.trans (specMap (pr φ i)).w.symm
  let Q : A.Point (Join.Joined φ ι) := Additive.ofMul (Over.homMk q hqk)
  refine ⟨Q, fun i => underlying_inj _ (hq i), fun Q' hq' => Eq.symm (underlying_inj A ?_)⟩
  change q = _
  apply glue_ext φ h₂ hU _ j
  · rw [hq]; exact h _ (hP j)
  intro i
  rw [hq]
  exact congrArg (underlying A) (hq' i).symm

/-- On the kernel of reduction modulo a square-zero ideal, multiplication
by a positive integer is both surjective and injective. -/
lemma divide_kernel [CharZero k] {n : ℕ} (hn : 0 < n)
    (x : A.Point R) (hx : A.map φ x = 0) :
    (∃ y, A.map φ y = 0 ∧ n • y = x) ∧ (n • x = 0 → x = 0) := by
  let j : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨q, hq, -⟩ := kernel_glue A φ hs h₂
    (fun i : Fin n => if i = j then x else 0) (by intro i; split <;> simp [hx])
  let q' (i : Fin n) := A.map (perm φ (Equiv.swap i j)) q
  have hq' (i l) : A.map (pr φ l) (q' i) = if l = i then x else 0 := by
    simp only [show l = i ↔ Equiv.swap i j l = j by simpa using
      ((Equiv.swap i j).injective.eq_iff (a := l) (b := i)).symm]
    rw [← hq]
    dsimp only [q']
    rw [← A.map_comp]
    have : (pr φ l).comp (perm φ (Equiv.swap i j)) = pr φ (Equiv.swap i j l) :=
      AlgHom.ext (fun _ => rfl)
    rw [this]
  have hsum : ∑ i, q' i = A.map (diag φ (Fin n)) x := by
    apply (kernel_glue A φ hs h₂ (fun _ : Fin n => x) (fun _ => hx)).unique
    · intro l; simp [map_sum, hq']
    · intro l

      have : (pr φ l).comp (diag φ (Fin n)) = AlgHom.id k R := AlgHom.ext (fun _ => rfl)
      rw [← A.map_comp, this, A.map_id]
  have hav : n • A.map (av φ h₂) q = x := by
    have e (i) : A.map (av φ h₂) (q' i) = A.map (av φ h₂) q := by
      rw [show q' i = A.map (perm φ (Equiv.swap i j)) q by rfl, ← A.map_comp, av_perm]
    have h := congrArg (A.map (av φ h₂)) hsum
    have : (av φ h₂).comp (diag φ (Fin n)) = AlgHom.id k R :=
      AlgHom.ext (fun _ => mean_diag φ _)
    rwa [map_sum, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← A.map_comp, this, A.map_id] at h
  constructor
  · refine ⟨_, ?_, hav⟩
    have : φ.comp (av φ h₂) = φ.comp (pr φ j) :=
      AlgHom.ext (map_mean φ j)
    rw [← A.map_comp, this, A.map_comp, hq, if_pos rfl, hx]
  · intro tors
    have : n • q = 0 := by
      apply (kernel_glue A φ hs h₂ (fun _ : Fin n => 0) (fun _ => map_zero _)).unique
      · intro i; rw [map_nsmul, hq]; split <;> simp [tors]
      · exact fun _ => map_zero _
    rw [← hav, ← map_nsmul, this, map_zero]

end SAV.Infinitesimal
