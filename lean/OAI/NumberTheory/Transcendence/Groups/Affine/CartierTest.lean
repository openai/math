module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The functor of points

Basic operations, product, multiplication.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set
open scoped TensorProduct


/-- A point of `X` with values in a ℂ-algebra `A`. -/
@[ext]
structure TestPoint (X : Type) (A : Type*) [Preaffine X] [CommRing A] [Algebra ℂ A] where
  hom : coords X →ₐ[ℂ] A

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
variable {A B C : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C]

namespace TestPoint

/-- Universal element. -/
def generic (X : Type) [Preaffine X] : TestPoint X (coords X) :=
  ⟨.id ..⟩

variable (A) in
/-- Constant point. -/
def of (x : X) : TestPoint X A := ⟨(Algebra.ofId ℂ A).comp (point x)⟩

variable (A) in
@[simp] theorem hom_of_apply (x : X) (f : coords X) :
    (of A x).hom f = algebraMap ℂ A (f.val x) := rfl

theorem hom_of_complex (x : X) : (of ℂ x).hom = point x := rfl

theorem bijective_of [Affine X] : Function.Bijective (of (X := X) ℂ) := by
  refine ⟨fun x y h => (Affine.bijective_point X).1 ?_, fun p => ?_⟩
  · rw [← hom_of_complex, ← hom_of_complex, h]
  · obtain ⟨x,hx⟩ := point_surjective p.hom
    exact ⟨x, TestPoint.ext hx⟩

def map {f : X → Y} (hf : Regular f) (p : TestPoint X A) : TestPoint Y A :=
  ⟨p.hom.comp hf.pull⟩

theorem hom_map {f : X → Y} (hf : Regular f) (p : TestPoint X A) :
    (p.map hf).hom = p.hom.comp hf.pull := rfl

@[simp] theorem map_id (p : TestPoint X A) : p.map regular_id = p := rfl

@[simp] theorem map_of {f : X → Y} (hf : Regular f) (x : X) :
    (of A x).map hf = of A (f x) := rfl

@[simp] theorem map_const (p : TestPoint X A) (y : Y) :
    p.map (regular_const (y := y)) = of A y := by
  ext f
  exact p.hom.commutes (f.val y)

theorem map_map {f : X → Y} {g : Y → Z} (hf : Regular f) (hg : Regular g)
    (p : TestPoint X A) :
    (p.map hf).map hg = p.map (hg.comp hf) := rfl

theorem map_congr {f g : X → Y} {hf : Regular f} {hg : Regular g} (p : TestPoint X A)
    (h : ∀ x, f x = g x) :
    p.map hf = p.map hg := by
  obtain rfl := funext h
  rfl

theorem map_injective {f : X → Y} (hf : ZInducing f) :
    Function.Injective (map (A := A) hf.regular) := by
  intro p q he
  ext g
  obtain ⟨g,rfl⟩ := hf.surjective_pull g
  exact DFunLike.congr_fun (congrArg hom he) g

def post (φ : A →ₐ[ℂ] B) (p : TestPoint X A) : TestPoint X B :=
  ⟨φ.comp p.hom⟩

theorem hom_post (φ : A →ₐ[ℂ] B) (p : TestPoint X A) :
    (p.post φ).hom = φ.comp p.hom := rfl

@[simp] theorem post_of (φ : A →ₐ[ℂ] B) (x : X) :
    (of A x).post φ = of B x := by
  ext f
  exact φ.commutes _

@[simp] theorem post_id (p : TestPoint X A) :
    p.post (.id ..) = p := rfl

theorem post_post (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) (p : TestPoint X A) :
    (p.post φ).post ψ = p.post (ψ.comp φ) := rfl

theorem map_post (φ : A →ₐ[ℂ] B) {f : X → Y} (hf : Regular f) (p : TestPoint X A) :
    (p.post φ).map hf = (p.map hf).post φ := rfl

theorem post_generic_hom (p : TestPoint X A) : (generic X).post p.hom = p := rfl

instance [Subsingleton A] : Unique (TestPoint X A) where
  default := ⟨default⟩
  uniq _ := TestPoint.ext (Subsingleton.elim ..)

theorem nonempty [Nontrivial A] (p : TestPoint X A) : Nonempty X := by
  by_contra! hX
  have : (0:coords X) = 1 := Subtype.ext (Subsingleton.elim ..)
  simpa using congrArg p.hom this

/-! ## Solutions of equations -/

variable {I J : Ideal (coords X)}

/-- A test point satisfies an ideal of equations. -/
def Solves (I : Ideal (coords X)) (p : TestPoint X A) : Prop :=
  I ≤ RingHom.ker p.hom

theorem solves_iff {p : TestPoint X A} :
    p.Solves I ↔ ∀ f ∈ I, p.hom f = 0 := .rfl

theorem solves_span {s : Set (coords X)} {p : TestPoint X A} :
    p.Solves (Ideal.span s) ↔ ∀ f ∈ s, p.hom f = 0 := Ideal.span_le

theorem solves_sup {p : TestPoint X A} :
    p.Solves (I ⊔ J) ↔ p.Solves I ∧ p.Solves J := sup_le_iff

theorem solves_iSup {ι : Sort*} {u : ι → Ideal (coords X)} {p : TestPoint X A} :
    p.Solves (⨆ i, u i) ↔ ∀ i, p.Solves (u i) := iSup_le_iff

theorem Solves.mono {p : TestPoint X A} (hp : p.Solves J) (h : I ≤ J) :
    p.Solves I := h.trans hp

@[simp] theorem solves_of_complex {x : X} :
    (of ℂ x).Solves I ↔ x ∈ zeroLocus I := .rfl

theorem Solves.post {p : TestPoint X A} (hp : p.Solves I) (φ : A →ₐ[ℂ] B) :
    (p.post φ).Solves I := by
  rw [solves_iff] at *
  intro f hf
  exact (congrArg φ (hp f hf)).trans (map_zero φ)

theorem solves_of {x : X} (hx : x ∈ zeroLocus I) : (of A x).Solves I := by
  rw [← post_of (Algebra.ofId ℂ A)]
  exact (solves_of_complex.mpr hx).post _

theorem solves_map {p : TestPoint X A} {f : X → Y} (hf : Regular f) {J : Ideal (coords Y)} :
    p.Solves (J.map hf.pull) ↔ (p.map hf).Solves J := Ideal.map_le_iff_le_comap

/-- The universal solution. -/
def universal (I : Ideal (coords X)) : TestPoint X (coords X ⧸ I) :=
  ⟨Ideal.Quotient.mkₐ ℂ I⟩

theorem universal_eq_zero {f : coords X} :
    (universal I).hom f = 0 ↔ f ∈ I := Ideal.Quotient.eq_zero_iff_mem

theorem solves_universal (I : Ideal (coords X)) : (universal I).Solves I :=
  fun _ hf => universal_eq_zero.mpr hf

def Solves.lift {p : TestPoint X A} (hp : p.Solves I) : coords X ⧸ I →ₐ[ℂ] A :=
  Ideal.Quotient.liftₐ I p.hom (solves_iff.mp hp)

@[simp] theorem Solves.post_lift {p : TestPoint X A} (hp : p.Solves I) :
    (universal I).post hp.lift = p := by
  ext
  rfl

theorem le_of_solves (h : ∀ (S : Type) [CommRing S] [Algebra ℂ S] (p : TestPoint X S),
    p.Solves J → p.Solves I) : I ≤ J := by
  intro f hf
  exact universal_eq_zero.mp (solves_iff.mp (h _ _ (solves_universal J)) f hf)

theorem eq_of_solves (h : ∀ (S : Type) [CommRing S] [Algebra ℂ S] (p : TestPoint X S),
    p.Solves I ↔ p.Solves J) : I = J :=
  le_antisymm (le_of_solves fun S _ _ p => (h S p).mpr) (le_of_solves fun S _ _ p => (h S p).mp)

theorem mem_range_map {f : X → Y} (hf : ZInducing f) {p : TestPoint Y A} :
    p ∈ range (map hf.regular) ↔ p.Solves (vanishingIdeal (range f)) := by
  rw [hf.regular.vanishingIdeal_range]
  constructor
  · rintro ⟨q,rfl⟩ g hg
    exact (congrArg q.hom (RingHom.mem_ker.mp hg)).trans (map_zero _)
  · intro h
    exact ⟨⟨hf.regular.pull.liftOfSurjective hf.surjective_pull p.hom h⟩,
      TestPoint.ext (AlgHom.liftOfSurjective_comp ..)⟩

theorem solves_vanishingIdeal {s : Set X} {p : TestPoint X A} :
    p.Solves (vanishingIdeal s) ↔ ∃ q : TestPoint s A, q.map regular_subtype_val = p := by
  simpa [mem_range] using (mem_range_map (p := p)
    (show ZInducing (Subtype.val : s → X) from zInducing_subtype_val)).symm

end TestPoint

/-! ## Products -/

/-- The tensor identification of the coordinates of a product. -/
def tensorCoordsEquiv (X Y : Type) [Preaffine X] [Preaffine Y] :
    coords X ⊗[ℂ] coords Y ≃ₐ[ℂ] coords (X × Y) :=
  AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift regular_fst.pull regular_snd.pull (fun _ _ => Commute.all ..))
    (by
      constructor
      · apply (injective_iff_map_eq_zero _).mpr
        let b := Module.Free.chooseBasis ℂ (coords X)
        intro z
        obtain ⟨g,rfl⟩ := TensorProduct.eq_repr_basis_left b z
        simp only [Finsupp.sum, map_sum, Algebra.TensorProduct.lift_tmul]
        intro hz
        apply Finset.sum_eq_zero
        intro i hi
        suffices g i = 0 by rw [this, TensorProduct.tmul_zero]
        apply Subtype.ext
        funext y
        refine linearIndependent_iff'.mp b.linearIndependent g.support
          (fun j => point y (g j)) ?_ i hi
        apply Subtype.ext
        funext x
        change point x (∑ j ∈ _, _ • b j) = 0
        replace hz := congrArg (point (x,y)) hz
        simp only [map_sum, map_mul, map_smul, map_zero, smul_eq_mul] at hz ⊢
        refine Eq.trans (Finset.sum_congr rfl ?_) hz
        intro j _
        exact mul_comm _ _
      · rw [← AlgHom.range_eq_top, eq_top_iff, ← sup_range_pull_prod]
        apply sup_le
        · rintro _ ⟨x,rfl⟩
          exact ⟨x ⊗ₜ 1, by simp⟩
        · rintro _ ⟨y,rfl⟩
          exact ⟨1 ⊗ₜ y, by simp⟩)

@[simp] theorem tensorCoordsEquiv_tmul (x : coords X) (y : coords Y) :
    tensorCoordsEquiv X Y (x ⊗ₜ y) = regular_fst.pull x * regular_snd.pull y :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all ..) _ _

namespace TestPoint

def pair (p : TestPoint X A) (q : TestPoint Y A) : TestPoint (X × Y) A :=
  ⟨(Algebra.TensorProduct.lift p.hom q.hom (fun _ _ => Commute.all ..)).comp
    (tensorCoordsEquiv X Y).symm.toAlgHom⟩

theorem hom_pair_mul (p : TestPoint X A) (q : TestPoint Y A) (x : coords X) (y : coords Y) :
    (p.pair q).hom (regular_fst.pull x * regular_snd.pull y) = p.hom x * q.hom y := by
  rw [← tensorCoordsEquiv_tmul]
  simp [pair, -tensorCoordsEquiv_tmul]

@[simp] theorem fst_pair (p : TestPoint X A) (q : TestPoint Y A) :
    (p.pair q).map regular_fst = p := by
  ext x
  simpa [hom_map] using p.hom_pair_mul q x 1

@[simp] theorem snd_pair (p : TestPoint X A) (q : TestPoint Y A) :
    (p.pair q).map regular_snd = q := by
  ext y
  simpa [hom_map] using p.hom_pair_mul q 1 y

theorem prod_ext {p q : TestPoint (X × Y) A}
    (hf : p.map regular_fst = q.map regular_fst)
    (hs : p.map regular_snd = q.map regular_snd) : p = q :=
  TestPoint.ext (coords_prod_hom_ext (congrArg hom hf) (congrArg hom hs))

@[simp] theorem pair_eta (p : TestPoint (X × Y) A) :
    (p.map regular_fst).pair (p.map regular_snd) = p :=
  prod_ext (fst_pair ..) (snd_pair ..)

variable (X Y A) in
def prodEquiv : TestPoint (X × Y) A ≃ TestPoint X A × TestPoint Y A where
  toFun p := (p.map regular_fst, p.map regular_snd)
  invFun z := z.1.pair z.2
  left_inv := pair_eta
  right_inv _ := Prod.ext (fst_pair ..) (snd_pair ..)

@[simp] theorem pair_of (x : X) (y : Y) :
    (of A x).pair (of A y) = of A (x,y) :=
  prod_ext (fst_pair ..) (snd_pair ..)

theorem post_pair (φ : A →ₐ[ℂ] B) (p : TestPoint X A) (q : TestPoint Y A) :
    (p.pair q).post φ = (p.post φ).pair (q.post φ) := by
  apply prod_ext <;> simp [map_post]

theorem map_prodMk {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g)
    (p : TestPoint X A) :
    p.map (hf.prodMk hg) = (p.map hf).pair (p.map hg) :=
  (p.map (hf.prodMk hg)).pair_eta.symm

/-! ## Multiplication -/

instance [One X] : One (TestPoint X A) := ⟨of A 1⟩

instance [Mul X] [RegularMul X] : Mul (TestPoint X A) := ⟨fun p q => (p.pair q).map regular_mul⟩

instance [Inv X] [RegularInv X] : Inv (TestPoint X A) := ⟨map regular_inv⟩

@[simp] theorem of_one [One X] : of A (1:X) = 1 := rfl

@[simp] theorem of_mul [Mul X] [RegularMul X] (x y : X) :
    of A (x*y) = of A x * of A y := by
  change _ = ((of A x).pair (of A y)).map regular_mul
  rw [pair_of, map_of]

@[simp] theorem of_inv [Inv X] [RegularInv X] (x : X) : of A x⁻¹ = (of A x)⁻¹ := rfl

@[simp] theorem post_one [One X] (φ : A →ₐ[ℂ] B) :
    (1 : TestPoint X A).post φ = 1 := post_of _ _

@[simp] theorem post_mul [Mul X] [RegularMul X] (φ : A →ₐ[ℂ] B) (p q : TestPoint X A) :
    (p*q).post φ = p.post φ * q.post φ := by
  change ((p.pair q).map regular_mul).post φ = _
  rw [← map_post, post_pair]
  rfl

@[simp] theorem post_inv [Inv X] [RegularInv X] (φ : A →ₐ[ℂ] B) (p : TestPoint X A) :
    (p⁻¹).post φ = (p.post φ)⁻¹ := rfl

theorem map_mul_fn [Mul Y] [RegularMul Y] {f g : X → Y} (hf : Regular f) (hg : Regular g)
    (p : TestPoint X A) :
    p.map (hf.mul hg) = p.map hf * p.map hg := by
  change (p.map (hf.prodMk hg)).map regular_mul = _
  rw [map_prodMk]
  rfl

instance [Monoid X] [RegularMul X] : Monoid (TestPoint X A) where
  one_mul p := by
    have := map_mul_fn (regular_const (y := 1)) regular_id p
    rw [map_const, map_id, of_one] at this
    rw [← this]
    exact p.map_congr (hg := regular_id) fun x => one_mul x
  mul_one p := by
    have := map_mul_fn regular_id (regular_const (y := 1)) p
    rw [map_const, map_id, of_one] at this
    rw [← this]
    exact p.map_congr (hg := regular_id) fun x => mul_one x
  mul_assoc p q r := by
    let s := p.pair (q.pair r)
    have hf := (regular_fst (X := X) (Y := X × X))
    have hg := regular_fst.comp (regular_snd (X := X) (Y := X × X))
    have hh := regular_snd.comp (regular_snd (X := X) (Y := X × X))
    have : s.map ((hf.mul hg).mul hh) = s.map (hf.mul (hg.mul hh)) :=
      s.map_congr fun _ => mul_assoc _ _ _
    rw [map_mul_fn (hf.mul hg) hh, map_mul_fn hf (hg.mul hh), map_mul_fn hf hg,
      map_mul_fn hg hh,
      ← map_map regular_snd regular_fst, ← map_map regular_snd regular_snd] at this
    simpa [s] using this

instance [Group X] [RegularMul X] [RegularInv X] : Group (TestPoint X A) where
  inv_mul_cancel p := by
    have : p.map (regular_inv.mul regular_id) = p.map (regular_const (y := 1)) :=
      p.map_congr fun _ => inv_mul_cancel _
    rwa [map_mul_fn regular_inv regular_id, map_const] at this

instance [CommMonoid X] [RegularMul X] : CommMonoid (TestPoint X A) where
  mul_comm p q := by
    have : (p.pair q).map (regular_fst.mul regular_snd) =
        (p.pair q).map (regular_snd.mul regular_fst) :=
      map_congr _ fun _ => mul_comm _ _
    rw [map_mul_fn regular_fst regular_snd, map_mul_fn regular_snd regular_fst] at this
    simpa using this

instance [CommGroup X] [RegularMul X] [RegularInv X] : CommGroup (TestPoint X A) where

theorem map_one_of [One X] [One Y] {f : X → Y} (hf : Regular f) (h : f 1 = 1) :
    (1 : TestPoint X A).map hf = 1 := by
  rw [← of_one, map_of, h, of_one]

theorem map_mul_of [Mul X] [RegularMul X] [Mul Y] [RegularMul Y]
    {f : X → Y} (hf : Regular f) (h : ∀ x y, f (x*y) = f x * f y)
    (p q : TestPoint X A) :
    (p*q).map hf = p.map hf * q.map hf := by
  have : (p.pair q).map (hf.comp regular_mul) =
      (p.pair q).map ((hf.comp regular_fst).mul (hf.comp regular_snd)) :=
    map_congr _ fun _ => h _ _
  rwa [map_mul_fn (hf.comp regular_fst) (hf.comp regular_snd),
    ← map_map regular_fst hf, ← map_map regular_snd hf, fst_pair, snd_pair] at this

section

variable [Monoid X] [RegularMul X] [Monoid Y] [RegularMul Y]

variable (A) in
def mapHom {f : X →* Y} (hf : Regular f) : TestPoint X A →* TestPoint Y A where
  toFun := map hf
  map_one' := map_one_of hf (_root_.map_one f)
  map_mul' := map_mul_of hf (_root_.map_mul f)

@[simp] theorem mapHom_apply {f : X →* Y} (hf : Regular f) (p : TestPoint X A) :
    mapHom A hf p = p.map hf := rfl

theorem map_mul_hom {f : X →* Y} (hf : Regular f) (p q : TestPoint X A) :
    (p*q).map hf = p.map hf * q.map hf := map_mul (mapHom A hf) p q

variable (X) in
def postHom (φ : A →ₐ[ℂ] B) : TestPoint X A →* TestPoint X B where
  toFun := post φ
  map_one' := post_one _
  map_mul' := post_mul _

variable (X A) in
def ofHom : X →* TestPoint X A where
  toFun := of A
  map_one' := rfl
  map_mul' := of_mul

variable (X Y A) in
def prodMulEquiv : TestPoint (X × Y) A ≃* TestPoint X A × TestPoint Y A where
  __ := prodEquiv X Y A
  map_mul' p q := Prod.ext (map_mul_of regular_fst (fun _ _ => rfl) p q)
    (map_mul_of regular_snd (fun _ _ => rfl) p q)

end

/-! ## Finite products -/

variable {ι : Type} {W : ι → Type} [∀ i, Preaffine (W i)]

def eval (p : TestPoint (∀ i, W i) A) (i : ι) : TestPoint (W i) A :=
  p.map (regular_apply i)

theorem pi_ext {p q : TestPoint (∀ i, W i) A}
    (h : ∀ i, p.eval i = q.eval i) : p = q :=
  TestPoint.ext (coords_pi_hom_ext fun i => congrArg hom (h i))

@[simp] theorem eval_of (x : ∀ i, W i) (i : ι) :
    (of A x).eval i = of A (x i) := rfl

@[simp] theorem eval_post (p : TestPoint (∀ i, W i) A) (φ : A →ₐ[ℂ] B) (i : ι) :
    (p.post φ).eval i = (p.eval i).post φ := rfl

@[simp] theorem eval_one [∀ i, One (W i)] (i : ι) :
    (1 : TestPoint (∀ i, W i) A).eval i = 1 := rfl

@[simp] theorem eval_mul [∀ i, Mul (W i)] [∀ i, RegularMul (W i)]
    (p q : TestPoint (∀ i, W i) A) (i : ι) :
    (p*q).eval i = p.eval i * q.eval i :=
  map_mul_of _ (fun _ _ => rfl) _ _

private theorem exists_eval_finset (w : ∀ i, TestPoint (W i) A) (s : Finset ι) :
    ∃ p : TestPoint (∀ i, W i) A, ∀ i ∈ s, p.eval i = w i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases subsingleton_or_nontrivial A with h|h
    · exact ⟨default,by simp⟩
    exact ⟨of A (fun i => (w i).nonempty.some), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp⟩ := ih
    have hu : Regular (fun z : (∀ i, W i) × W i => Function.update z.1 i z.2) := by
      apply regular_pi
      intro j
      by_cases hj : j = i
      · subst j
        simpa using (regular_snd (X := (∀ i, W i)) (Y := W i))
      · exact ((regular_apply j).comp regular_fst).congr fun _ => (Function.update_of_ne hj ..).symm
    refine ⟨(p.pair (w i)).map hu, ?_⟩
    intro j hj'
    rw [eval, map_map]
    rcases Finset.mem_insert.mp hj' with rfl | hj
    · exact (map_congr _ (fun _ => Function.update_self ..)).trans (snd_pair ..)
    · have hne : j ≠ i := by rintro rfl; exact hi hj
      refine (map_congr (hg := (regular_apply j).comp regular_fst) _
        (fun _ => Function.update_of_ne hne ..)).trans ?_
      rw [← map_map regular_fst (regular_apply j), fst_pair]
      exact hp j hj

theorem bijective_eval [Finite ι] :
    Function.Bijective (eval (A := A) (W := W)) := by
  refine ⟨fun _ _ h => pi_ext (congrFun h), fun w => ?_⟩
  let := Fintype.ofFinite ι
  obtain ⟨p,hp⟩ := exists_eval_finset w Finset.univ
  exact ⟨p,funext fun i => hp _ (Finset.mem_univ i)⟩

-- Keep argument order W, A
def piEquiv (W : ι → Type) (A : Type*) [∀ i, Preaffine (W i)] [CommRing A] [Algebra ℂ A]
    [Finite ι] :
    TestPoint (∀ i, W i) A ≃ ∀ i, TestPoint (W i) A :=
  Equiv.ofBijective eval bijective_eval

def piMulEquiv (W : ι → Type) (A : Type*) [∀ i, Preaffine (W i)]
    [∀ i, Monoid (W i)] [∀ i, RegularMul (W i)] [CommRing A] [Algebra ℂ A] [Finite ι] :
    TestPoint (∀ i, W i) A ≃* ∀ i, TestPoint (W i) A where
  __ := piEquiv W A
  map_mul' p q := funext fun _ => eval_mul p q _

end TestPoint
end OAI.NumberTheory.Transcendence.Groups
