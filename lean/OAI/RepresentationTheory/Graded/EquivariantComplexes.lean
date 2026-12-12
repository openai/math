import OAI.RepresentationTheory.Graded.TwistingCochains

/-!
Matrix entries of maps between equivariant complexes and compatibility with pairings.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G : Type} [Group G] {O : CoordinateRing G}
    {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {α : RationalRep O U} {ρ : RationalRep O V} {σ : RationalRep O W}
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

def EquivariantComplex (D : Complex ℂ V) (ρ : RationalRep O V) : Prop :=
  ∀ g, ChainCompatible D D (ρ g)

namespace EquivariantComplex

theorem d (h : EquivariantComplex D ρ) : ρ.Intertwines ρ D.d :=
  fun g v => ((h g).d v).symm

theorem trivial (O : CoordinateRing G) (D : Complex ℂ V) :
    EquivariantComplex D (RationalRep.trivial O V) :=
  fun _ => ChainCompatible.id _

theorem compatibleAction_iff (r : RegularGroup O) :
    (DilationGroup.constantDilation r).CompatibleAction D ρ ↔ EquivariantComplex D ρ :=
  ⟨fun h g => ⟨(DilationGroup.compat_constantDilation r ρ).mp h.compat g, fun v => (h.d g v).symm⟩,
   fun h => ⟨(DilationGroup.compat_constantDilation r ρ).mpr (fun g => (h g).grade), h.d⟩⟩

theorem scale (h : EquivariantComplex D ρ) (z : GradingTorus) :
    ρ.Intertwines ρ (RepresentationTheory.Graded.scale D.toGrading z) :=
  fun g v => ((h g).grade.scale z v).symm

theorem inv (h : EquivariantComplex D ρ) : Subcomplex D ρ.invariants :=
  ⟨fun z _ => (h.scale z).mem_invariants, fun _ => h.d.mem_invariants⟩

/-- Invariant complex. -/
def fixed (h : EquivariantComplex D ρ) : Complex ℂ ρ.invariants := h.inv.sub

theorem into (h : EquivariantComplex D ρ) : ChainCompatible h.fixed D ρ.invariants.subtype :=
  h.inv.into

theorem mem_fixed (h : EquivariantComplex D ρ) {i : Degree} {x : ρ.invariants} :
    x ∈ h.fixed.component i ↔ x.val ∈ D.component i :=
  h.inv.grade.mem_sub

end EquivariantComplex

section
variable {X : Submodule ℂ U} {Y : Submodule ℂ V} {Z : Submodule ℂ W}

theorem ChainCompatible.restrict (hX : Subcomplex C X) (hY : Subcomplex D Y)
    {l : U →ₗ[ℂ] V} (h : ChainCompatible C D l) (hs : ∀ x ∈ X, l x ∈ Y) :
    ChainCompatible hX.sub hY.sub (l.restrict hs) :=
  hY.into.cancel_left Subtype.val_injective (h.comp hX.into)

def restrictPair (b : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (h : ∀ x ∈ X, ∀ y ∈ Y, b x y ∈ Z) :
    X →ₗ[ℂ] Y →ₗ[ℂ] Z where
  toFun x := (b x.val).restrict (h _ x.property)
  map_add' x x' := by
    ext y; exact congrArg (· y.val) (map_add b x.val x'.val)
  map_smul' c x := by
    ext y; exact congrArg (· y.val) (map_smul b c x.val)

theorem IsChainPairing.restrict (hX : Subcomplex C X) (hY : Subcomplex D Y) (hZ : Subcomplex E Z)
    {b : U →ₗ[ℂ] V →ₗ[ℂ] W} (h : IsChainPairing C D E b)
    (hs : ∀ x ∈ X, ∀ y ∈ Y, b x y ∈ Z) :
    IsChainPairing hX.sub hY.sub hZ.sub (restrictPair b hs) where
  grade _ _ _ _ hx hy := hZ.grade.mem_sub.mpr (h.grade (hX.into.grade hx) (hY.into.grade hy))
  d x y := by
    apply Subtype.ext
    change E.d (b x.val y.val) =
      b (C.d x.val) y.val + b (flipSign hX.sub.toGrading x).val (D.d y.val)
    rw [show (flipSign hX.sub.toGrading x).val = flipSign C.toGrading x.val from
      hX.into.grade.scale minus x, h.d]

end

theorem ChainCompatible.fixed {G' : Type} [Group G'] {O' : CoordinateRing G'} {σ : RationalRep O' W}
    (h : EquivariantComplex D ρ) (h' : EquivariantComplex E σ) {l : V →ₗ[ℂ] W}
      (hl : ChainCompatible D E l)
    (he : ∀ x ∈ ρ.invariants, l x ∈ σ.invariants) :
    ChainCompatible h.fixed h'.fixed (l.restrict he) :=
  hl.restrict h.inv h'.inv he

theorem IsChainPairing.fixed (h : EquivariantComplex C α) (h' : EquivariantComplex D ρ)
    (h'' : EquivariantComplex E σ)
    {b : U →ₗ[ℂ] V →ₗ[ℂ] W} (hb : IsChainPairing C D E b)
    (he : ∀ x ∈ α.invariants, ∀ y ∈ ρ.invariants, b x y ∈ σ.invariants) :
    IsChainPairing h.fixed h'.fixed h''.fixed (restrictPair b he) :=
  hb.restrict h.inv h'.inv h''.inv he

variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B} {η : RationalRep O A}

def subDG (F : DGAlgebra ℂ A) (Q : Subalgebra ℂ A) (h : Subcomplex F.toComplex Q.toSubmodule) :
    DGAlgebra ℂ Q where
  toComplex := h.sub
  one_mem := h.grade.mem_sub.mpr F.one_mem
  mul_mem _ _ _ _ hx hy :=
    h.grade.mem_sub.mpr (F.mul_mem (h.into.grade hx) (h.into.grade hy))
  leibniz _ _ hx y := Subtype.ext (F.leibniz (h.into.grade hx) y.val)

theorem subDG_map (F : DGAlgebra ℂ A) (Q : Subalgebra ℂ A)
    (h : Subcomplex F.toComplex Q.toSubmodule) :
    IsDGMap (subDG F Q h) F Q.val :=
  IsDGMap.of_chainCompatible h.into

structure EquivariantDGA (F : DGAlgebra ℂ A) (η : RationalRep O A) : Prop where
  equivariantComplex : EquivariantComplex F.toComplex η
  acts : MultiplicativeAction η

def MultiplicativeAction.fixed (h : MultiplicativeAction η) : Subalgebra ℂ A where
  carrier := η.invariants
  add_mem' := η.invariants.add_mem
  mul_mem' hx hy g := by rw [h.mul,hx g,hy g]
  algebraMap_mem' c g := (h.hom g).commutes c

namespace EquivariantDGA

theorem trivial (O : CoordinateRing G) (F : DGAlgebra ℂ A) :
    EquivariantDGA F (RationalRep.trivial O A) :=
  ⟨EquivariantComplex.trivial _ _, ⟨fun _ => rfl, fun _ _ _ => rfl⟩⟩

abbrev alg (h : EquivariantDGA F η) := h.acts.fixed

def fixed (h : EquivariantDGA F η) : DGAlgebra ℂ h.alg :=
  subDG F h.alg h.equivariantComplex.inv

theorem into (h : EquivariantDGA F η) : IsDGMap h.fixed F h.alg.val :=
  subDG_map ..

end EquivariantDGA

def restrictAlg {Q : Subalgebra ℂ A} {Q' : Subalgebra ℂ B}
    (f : A →ₐ[ℂ] B) (h : ∀ x ∈ Q, f x ∈ Q') : Q →ₐ[ℂ] Q' :=
  (f.comp Q.val).codRestrict Q' fun x => h _ x.property

theorem IsDGMap.fixed {G' : Type} [Group G'] {O' : CoordinateRing G'} {θ : RationalRep O' B}
    (h : EquivariantDGA F η) (h' : EquivariantDGA T θ)
    {f : A →ₐ[ℂ] B} (hf : IsDGMap F T f) (he : ∀ x ∈ h.alg, f x ∈ h'.alg) :
    IsDGMap h.fixed h'.fixed (restrictAlg f he) :=
  IsDGMap.of_chainCompatible (hf.chainCompatible.fixed h.equivariantComplex h'.equivariantComplex
      he)

end

end OAI.RepresentationTheory.Graded

/-! Rectangular matrices over a module. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace Entry

variable {I J K L : Type}
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]

def map (f : V →ₗ[ℂ] W) :
    Matrix I J V →ₗ[ℂ] Matrix I J W where
  toFun X := X.map f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem map_apply (f : V →ₗ[ℂ] W) (X : Matrix I J V) (i j) :
    map f X i j = f (X i j) := rfl

theorem map_comp (g : V →ₗ[ℂ] W) (f : U →ₗ[ℂ] V) (X : Matrix I J U) :
    map (g ∘ₗ f) X = map g (map f X) := rfl

def pair [Fintype J] (b : U →ₗ[ℂ] V →ₗ[ℂ] W) :
    Matrix I J U →ₗ[ℂ] Matrix J K V →ₗ[ℂ] Matrix I K W where
  toFun X :=
    { toFun := fun Y => Matrix.of fun i k => ∑ j, b (X i j) (Y j k)
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.smul_sum] }
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]

theorem pair_apply [Fintype J] (b : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (X : Matrix I J U) (Y : Matrix J K V) (i k) :
    pair b X Y i k = ∑ j, b (X i j) (Y j k) := rfl

def left [Fintype J] :
    Matrix I J ℂ →ₗ[ℂ] Matrix J K V →ₗ[ℂ] Matrix I K V :=
  pair (LinearMap.lsmul ℂ V)

def right [Fintype J] :
    Matrix J K ℂ →ₗ[ℂ] Matrix I J V →ₗ[ℂ] Matrix I K V :=
  (pair (LinearMap.lsmul ℂ V).flip).flip

section
variable [Fintype J]

theorem left_apply (M : Matrix I J ℂ) (X : Matrix J K V) (i k) :
    left M X i k = ∑ j, M i j • X j k := rfl

theorem right_apply (M : Matrix J K ℂ) (X : Matrix I J V) (i k) :
    right M X i k = ∑ j, M j k • X i j := rfl

theorem map_left (f : V →ₗ[ℂ] W) (M : Matrix I J ℂ) (X : Matrix J K V) :
    map f (left M X) = left M (map f X) := by ext; simp [left_apply]

theorem map_right (f : V →ₗ[ℂ] W) (M : Matrix J K ℂ) (X : Matrix I J V) :
    map f (right M X) = right M (map f X) := by ext; simp [right_apply]

theorem left_eq (M : Matrix I J ℂ) (X : Matrix J K ℂ) :
    left M X = M * X := rfl

theorem right_eq (M : Matrix J K ℂ) (X : Matrix I J ℂ) :
    right M X = X * M := by ext; simp [right_apply, Matrix.mul_apply, mul_comm]

@[simp] theorem left_one [DecidableEq J] (X : Matrix J K V) :
    left (1 : Matrix J J ℂ) X = X := by ext; simp [left_apply, Matrix.one_apply]

@[simp] theorem right_one [DecidableEq J] (X : Matrix I J V) :
    right (1 : Matrix J J ℂ) X = X := by ext; simp [right_apply, Matrix.one_apply]

variable [Fintype K]

theorem left_mul (M : Matrix I J ℂ) (N : Matrix J K ℂ) (X : Matrix K L V) :
    left (M * N) X = left M (left N X) := by
  ext; simp only [left_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem right_mul (M : Matrix J K ℂ) (N : Matrix K L ℂ) (X : Matrix I J V) :
    right (M * N) X = right N (right M X) := by
  ext; simp only [right_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    smul_smul, mul_comm]
  rw [Finset.sum_comm]

theorem left_right (M : Matrix I J ℂ) (N : Matrix K L ℂ) (X : Matrix J K V) :
    left M (right N X) = right N (left M X) := by
  ext; simp only [right_apply, left_apply, Finset.smul_sum, smul_smul, mul_comm]
  rw [Finset.sum_comm]

variable (b : U →ₗ[ℂ] V →ₗ[ℂ] W)

theorem left_pair (M : Matrix I J ℂ) (X : Matrix J K U) (Y : Matrix K L V) :
    left M (pair b X Y) = pair b (left M X) Y := by
  ext; simp only [left_apply, pair_apply, Finset.smul_sum, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]

theorem right_pair (M : Matrix K L ℂ) (X : Matrix I J U) (Y : Matrix J K V) :
    right M (pair b X Y) = pair b X (right M Y) := by
  ext; simp only [right_apply, pair_apply, Finset.smul_sum, map_sum, map_smul]
  rw [Finset.sum_comm]

theorem pair_slide (M : Matrix J K ℂ) (X : Matrix I J U) (Y : Matrix K L V) :
    pair b (right M X) Y = pair b X (left M Y) := by
  ext; simp only [right_apply, left_apply, pair_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]

end

section Ring
variable {A : Type} [Ring A] [_root_.Algebra ℂ A] [Fintype J]

theorem left_matrix (M : Matrix I J ℂ) (X : Matrix J K A) :
    left M X = M.map (algebraMap ℂ A) * X := by
  ext; simp [Matrix.mul_apply, left_apply, Algebra.smul_def]

theorem right_matrix (M : Matrix J K ℂ) (X : Matrix I J A) :
    right M X = X * M.map (algebraMap ℂ A) := by
  ext; simp [Matrix.mul_apply, right_apply, Algebra.smul_def, Algebra.commutes]

end Ring

variable [Fintype I] [Fintype J] [Fintype K]

variable (I J) in
def act {G : Type} [Group G] {O : CoordinateRing G} (ρ : RationalRep O V) :
    RationalRep O (Matrix I J V) where
  act g := map (ρ g)
  one _ := by ext; simp
  mul _ _ _ := by ext; simp [ρ.mul]
  poly _ := IsPolynomial.matrix (fun _ _ => ρ.poly _)

variable (I J) in
def levels (M : Grading ℂ V) : Grading ℂ (Matrix I J V) :=
  install (act I J (scale M))

theorem scale_levels (M : Grading ℂ V) (z : GradingTorus) (X : Matrix I J V) :
    scale (levels I J M) z X = map (scale M z) X := by
  rw [levels, scale_install]; rfl

theorem mem_levels {M : Grading ℂ V} {d : Degree} {X : Matrix I J V} :
    X ∈ (levels I J M).component d ↔ ∀ i j, X i j ∈ M.component d := by
  simp only [mem_degree, scale_levels]
  exact ⟨fun h i j z => congrArg (fun Y => Y i j) (h z),
    fun h z => Matrix.ext (fun i j => h i j z)⟩

variable {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable (I J) in
def cx (D : Complex ℂ V) : Complex ℂ (Matrix I J V) where
  toGrading := levels I J D.toGrading
  d := map D.d
  d_sq _ := Matrix.ext (fun _ _ => D.d_sq _)
  d_mem _ _ h := mem_levels.mpr (fun i j => D.d_mem (mem_levels.mp h i j))

theorem mem {d : Degree} {X : Matrix I J V} :
    X ∈ (cx I J D).component d ↔ ∀ i j, X i j ∈ D.component d :=
  mem_levels

@[simp] theorem d_apply (D : Complex ℂ V) (X : Matrix I J V) (i j) :
    (cx I J D).d X i j = D.d (X i j) := rfl

theorem entry (D : Complex ℂ V) (i : I) (j : J) :
    ChainCompatible (cx I J D) D (Matrix.entryLinearMap ℂ V i j) :=
  ⟨fun _ _ h => mem.mp h i j, fun _ => rfl⟩

theorem chainCompatible_iff {l : U →ₗ[ℂ] Matrix I J V} :
    ChainCompatible C (cx I J D) l ↔
    ∀ i j, ChainCompatible C D ((Matrix.entryLinearMap ℂ V i j) ∘ₗ l) :=
  ⟨fun h _ _ => (entry _ _ _).comp h,
    fun h => ⟨fun _ _ hu => mem.mpr (fun i j => (h i j).grade hu),
      fun u => Matrix.ext (fun i j => (h i j).d u)⟩⟩

theorem chainCompatible_map {f : V →ₗ[ℂ] W} (h : ChainCompatible D E f) :
    ChainCompatible (cx I J D) (cx I J E) (map f) :=
  chainCompatible_iff.mpr (fun i j => h.comp (entry _ i j))

theorem chainCompatible_left (D : Complex ℂ V) (M : Matrix I J ℂ) :
    ChainCompatible (cx J K D) (cx I K D) (left M) where
  grade _ _ h := mem.mpr fun i k => by
    rw [left_apply]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (mem.mp h j k))
  d _ := (map_left ..).symm

theorem chainCompatible_right (D : Complex ℂ V) (M : Matrix J K ℂ) :
    ChainCompatible (cx I J D) (cx I K D) (right M) where
  grade _ _ h := mem.mpr fun i k => by
    rw [right_apply]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (mem.mp h i j))
  d _ := (map_right ..).symm

theorem pair_ok {b : U →ₗ[ℂ] V →ₗ[ℂ] W} (h : IsChainPairing C D E b) :
    IsChainPairing (cx I J C) (cx J K D) (cx I K E) (pair b) where
  grade _ _ _ _ hx hy := mem.mpr fun i k => Submodule.sum_mem _
    (fun j _ => h.grade (mem.mp hx i j) (mem.mp hy j k))
  d X Y := by
    ext i k
    simp only [d_apply, pair_apply, map_sum, h.d, Finset.sum_add_distrib, Matrix.add_apply]
    simp only [flipSign, cx, scale_levels, map_apply]

end Entry

end

end OAI.RepresentationTheory.Graded
