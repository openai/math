import OAI.RepresentationTheory.Algebraic.CoordinateRing

/-!
Rational group actions and their matrix coefficients under duality and tensor products.
-/

/-! Rational actions on a vector space. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}

/-- Group law is regular. -/
structure RegularGroup (O : CoordinateRing G) : Prop where
  reg_mul : IsRegular (O.prod O) O (fun p => p.1 * p.2)
  reg_inv : IsRegular O O (fun g => g⁻¹)

/-- A rational representation on V. -/
structure RationalRep (O : CoordinateRing G) (V : Type) [AddCommGroup V] [Module ℂ V] where
  act : G → V →ₗ[ℂ] V
  one (v : V) : act 1 v = v
  mul (g h : G) (v : V) : act (g*h) v = act g (act h v)
  poly (v : V) : IsPolynomial O (fun g => act g v)

namespace RationalRep

instance : CoeFun (RationalRep O V) (fun _ => G → V →ₗ[ℂ] V) := ⟨act⟩

variable (ρ : RationalRep O V) (σ : RationalRep O W)

@[ext] theorem ext {ρ ρ' : RationalRep O V} (h : ∀ g v, ρ g v = ρ' g v) : ρ = ρ' := by
  have : ρ.act = ρ'.act := funext fun g => LinearMap.ext (h g)
  cases ρ; cases ρ'; congr

attribute [simp] one

@[simp] theorem inv_apply_apply (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← ρ.mul, inv_mul_cancel, ρ.one]

@[simp] theorem apply_inv_apply (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← ρ.mul, mul_inv_cancel, ρ.one]

def invariants : Submodule ℂ V where
  carrier := {v | ∀ g, ρ g v = v}
  add_mem' hv hw g := by rw [map_add, hv, hw]
  zero_mem' _ := map_zero _
  smul_mem' c _ hv g := by rw [map_smul, hv]

theorem mem_invariants (v : V) : v ∈ ρ.invariants ↔ ∀ g, ρ g v = v := .rfl

def Intertwines (l : V →ₗ[ℂ] W) : Prop :=
  ∀ g v, l (ρ g v) = σ g (l v)

/-- Space of intertwiners. -/
def hom : Submodule ℂ (V →ₗ[ℂ] W) where
  carrier := Set.ofPred (ρ.Intertwines σ)
  add_mem' hv hw g v := by simp only [LinearMap.add_apply, hv g v, hw g v, map_add]
  zero_mem' _ _ := by simp
  smul_mem' c _ hv g v := by simp only [LinearMap.smul_apply, hv g v, map_smul]

variable {ρ σ}

theorem maps_hom (l : ρ.hom σ) : ρ.Intertwines σ l.val := l.property

theorem hom_comm (l : ρ.hom σ) (g : G) (v : V) :
    l.val (ρ g v) = σ g (l.val v) :=
  l.property g v

theorem maps_id (ρ : RationalRep O V) : ρ.Intertwines ρ LinearMap.id :=
  fun _ _ => rfl

theorem Intertwines.comp {τ : RationalRep O U} {m : W →ₗ[ℂ] U} {l : V →ₗ[ℂ] W}
    (hm : σ.Intertwines τ m) (hl : ρ.Intertwines σ l) : ρ.Intertwines τ (m ∘ₗ l) :=
  fun g v => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hl, hm]

theorem Intertwines.symm {e : V ≃ₗ[ℂ] W} (h : ρ.Intertwines σ e.toLinearMap) :
    σ.Intertwines ρ e.symm.toLinearMap := by
  intro g w
  apply e.injective
  simpa using (h g (e.symm w)).symm

theorem Intertwines.mem_invariants {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l)
    {v : V} (hv : v ∈ ρ.invariants) : l v ∈ σ.invariants :=
  fun g => by rw [← h, hv g]

def Intertwines.post {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) (τ : RationalRep O U) :
    τ.hom ρ →ₗ[ℂ] τ.hom σ where
  toFun f := ⟨_, h.comp (maps_hom f)⟩
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

variable (ρ σ)

/-- Restriction along group homomorphism. -/
def along (p : H →* G) (hp : IsRegular P O p) : RationalRep P V where
  act g := ρ (p g)
  one := by simp
  mul := by intros; rw [map_mul, mul]
  poly v := (ρ.poly v).comp hp

/-- Same action for new coordinates. -/
def changeCoordinates (O' : CoordinateRing G) (h : ∀ v : V, IsPolynomial O' (fun g => ρ g v)) :
    RationalRep O' V :=
  ⟨ρ.act, ρ.one, ρ.mul, h⟩

/-- Construct action from generators (surjective map). -/
def desc (l : V →ₗ[ℂ] W) (hl : Function.Surjective l)
    (a : G → W →ₗ[ℂ] W) (h : ∀ g v, l (ρ g v) = a g (l v)) : RationalRep O W where
  act := a
  one w := by obtain ⟨v,rfl⟩ := hl w; rw [← h, ρ.one]
  mul g g' w := by obtain ⟨v,rfl⟩ := hl w; rw [← h, ← h, ← h, ρ.mul]
  poly w := by
    obtain ⟨v, rfl⟩ := hl w
    exact ((ρ.poly v).map l).congr (fun _ => h _ _)

/-- Construct action from embedding. -/
def embed (l : W →ₗ[ℂ] V) (hl : Function.Injective l)
    (a : G → W →ₗ[ℂ] W) (h : ∀ g w, l (a g w) = ρ g (l w)) : RationalRep O W where
  act := a
  one w := hl (by rw [h, ρ.one])
  mul _ _ _ := hl (by rw [h, h, h, ρ.mul])
  poly w := IsPolynomial.comap l hl ((ρ.poly (l w)).congr (fun _ => (h _ _).symm))

def transport (e : V ≃ₗ[ℂ] W) : RationalRep O W :=
  ρ.desc e.toLinearMap e.surjective (fun g => e.conj (ρ g)) (by simp)

@[simp] theorem transport_apply (e : V ≃ₗ[ℂ] W) (g : G) (w : W) :
    ρ.transport e g w = e (ρ g (e.symm w)) := rfl

theorem maps_transport (e : V ≃ₗ[ℂ] W) :
    ρ.Intertwines (ρ.transport e) e.toLinearMap := fun _ _ => by simp

def Stable (S : Submodule ℂ V) : Prop :=
  ∀ g, ∀ ⦃v⦄, v ∈ S → ρ g v ∈ S

def sub (S : Submodule ℂ V) (h : ρ.Stable S) : RationalRep O S :=
  ρ.embed S.subtype Subtype.val_injective
    (fun g => (ρ g).restrict (fun _ hv => h g hv)) (fun _ _ => rfl)

theorem maps_sub (S : Submodule ℂ V) (h) : (ρ.sub S h).Intertwines ρ S.subtype :=
  fun _ _ => rfl

def quot (S : Submodule ℂ V) (h : ρ.Stable S) : RationalRep O (V ⧸ S) :=
  ρ.desc S.mkQ S.mkQ_surjective (fun g => S.mapQ S (ρ g) (h g)) (fun _ _ => rfl)

theorem maps_quot (S : Submodule ℂ V) (h) : ρ.Intertwines (ρ.quot S h) S.mkQ :=
  fun _ _ => rfl

variable {ρ σ}

theorem Intertwines.ker {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) : ρ.Stable l.ker := by
  intro g v (hv : l v = 0)
  rw [LinearMap.mem_ker, h, hv, map_zero]

theorem Intertwines.range {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) : σ.Stable l.range :=
  fun g _ ⟨v, hv⟩ => ⟨ρ g v, by rw [h, hv]⟩

def trivial (O : CoordinateRing G) (V : Type) [AddCommGroup V] [Module ℂ V] : RationalRep O V :=
  ⟨fun _ => LinearMap.id, fun _ => rfl, fun _ _ _ => rfl, fun v => IsPolynomial.const v⟩

variable (ρ σ)

def prod : RationalRep O (V × W) where
  act g := (ρ g).prodMap (σ g)
  one v := Prod.ext (ρ.one v.1) (σ.one v.2)
  mul g h v := Prod.ext (ρ.mul g h v.1) (σ.mul g h v.2)
  poly v := (ρ.poly v.1).pair (σ.poly v.2)

@[simp] theorem prod_apply (g : G) (v : V × W) :
    ρ.prod σ g v = (ρ g v.1, σ g v.2) := rfl

def tensor : RationalRep O (V ⊗[ℂ] W) where
  act g := TensorProduct.map (ρ g) (σ g)
  one v := by
    induction v with
    | tmul => simp
    | add _ _ ih ih' => rw [map_add, ih, ih']
  mul g h v := by
    induction v with
    | tmul => simp [mul]
    | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']
  poly v := by
    induction v with
    | tmul v w =>
      simp only [TensorProduct.map_tmul]
      exact (ρ.poly v).tmul (σ.poly w)
    | add _ _ ih ih' => simpa only [map_add] using ih.add ih'

@[simp] theorem tensor_act (g : G) : ρ.tensor σ g = TensorProduct.map (ρ g) (σ g) := rfl

/-- Action on linear maps. -/
def conj (g : G) : (V →ₗ[ℂ] W) →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun l := σ g ∘ₗ l ∘ₗ ρ g⁻¹
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem conj_apply (g : G) (l : V →ₗ[ℂ] W) (v : V) :
    ρ.conj σ g l v = σ g (l (ρ g⁻¹ v)) := rfl

@[simp] theorem conj_one (l : V →ₗ[ℂ] W) : ρ.conj σ 1 l = l := by
  ext; simp [conj_apply]

theorem conj_mul (g h : G) (l : V →ₗ[ℂ] W) :
    ρ.conj σ (g*h) l = ρ.conj σ g (ρ.conj σ h l) := by
  ext; simp [conj_apply, mul]

@[simp] theorem conj_eval (g : G) (l : V →ₗ[ℂ] W) (v : V) :
    ρ.conj σ g l (ρ g v) = σ g (l v) := by
  simp [conj_apply]

theorem maps_iff_conj (l : V →ₗ[ℂ] W) :
    ρ.Intertwines σ l ↔ ∀ g, ρ.conj σ g l = l := by
  refine ⟨fun h g => LinearMap.ext fun v => ?_, fun h g v => ?_⟩
  · rw [conj_apply, ← h, apply_inv_apply]
  · exact (congrArg (fun m : V →ₗ[ℂ] W => m (ρ g v)) (h g).symm).trans (conj_eval ..)

theorem conj_poly (h : RegularGroup O) (l : V →ₗ[ℂ] W) (v : V) :
    IsPolynomial O (fun g => ρ.conj σ g l v) :=
  (((ρ.poly v).comp h.reg_inv).map l).app σ.poly

/-- Internal Hom for finite-dimensional domain. -/
def lin [FiniteDimensional ℂ V] (h : RegularGroup O) : RationalRep O (V →ₗ[ℂ] W) :=
  ⟨ρ.conj σ, ρ.conj_one σ, ρ.conj_mul σ, fun l => IsPolynomial.linear (ρ.conj_poly σ h l)⟩

theorem poly_act [FiniteDimensional ℂ V] : IsPolynomial O ρ.act :=
  IsPolynomial.linear ρ.poly

/-- Project action with a functional. -/
def project (μ : Dual ℂ (G → ℂ)) : V →ₗ[ℂ] V :=
  integrate μ ∘ₗ LinearMap.pi ρ.act

theorem project_dual (μ : Dual ℂ (G → ℂ)) (v : V) (l : Dual ℂ V) :
    l (ρ.project μ v) = μ (fun g => l (ρ g v)) :=
  integrate_dual μ (ρ.poly v) l

variable {ρ σ}

theorem Intertwines.project {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l)
    (μ : Dual ℂ (G → ℂ)) (v : V) :
    l (ρ.project μ v) = σ.project μ (l v) := by
  refine (integrate_map μ (ρ.poly v) l).symm.trans ?_
  simp_rw [h _ v]
  rfl

end RationalRep

end

end OAI.RepresentationTheory.Algebraic

/-! Actions by matrices. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

variable {G : Type} [Group G] {O : CoordinateRing G}
variable {I J : Type} [Fintype I] [Fintype J]

structure MatrixRep (O : CoordinateRing G) (I : Type) [Fintype I] where
  m : G → Matrix I I ℂ
  one' : m 1 = 1
  mul (g h : G) : m (g*h) = m g * m h
  regular (i j : I) : (fun g => m g i j) ∈ O

namespace MatrixRep

variable (A : MatrixRep O I)

@[simp] theorem one [DecidableEq I] : A.m 1 = 1 := by
  convert A.one'

theorem poly : IsPolynomial O A.m :=
  IsPolynomial.matrix (fun i j => IsPolynomial.scalar.mpr (A.regular i j))

def rep : RationalRep O (I → ℂ) where
  act g := Matrix.toLin' (A.m g)
  one v := by simp
  mul g h v := by simp [A.mul]
  poly v := A.poly.map ((LinearMap.applyₗ v) ∘ₗ Matrix.toLin'.toLinearMap)

theorem rep_act [DecidableEq I] (g : G) :
    A.rep g = Matrix.toLin' (A.m g) := rfl

theorem rep_apply (g : G) (v : I → ℂ) : A.rep g v = (A.m g).mulVec v := rfl

/-- Standard vector. -/
def std (i : I) : I → ℂ := Pi.basisFun ℂ I i

@[simp] theorem std_apply [DecidableEq I] (i j : I) :
    std i j = if j = i then 1 else 0 := by
  simp [std, Pi.single_apply]

theorem sum_std (v : I → ℂ) : ∑ i, v i • std i = v := by
  ext; simp

@[simp] theorem rep_std_apply (g : G) (j i : I) :
    A.rep g (std j) i = A.m g i j := by
  rw [rep_apply, std, Pi.basisFun_apply, Matrix.mulVec_single]
  simp

theorem rep_std (g : G) (j : I) :
    A.rep g (std j) = ∑ i, A.m g i j • std i := by
  ext; simp

theorem maps_iff (ρ : RationalRep O V) (l : (I → ℂ) →ₗ[ℂ] V) :
    A.rep.Intertwines ρ l ↔ ∀ g j, ρ g (l (std j)) = ∑ i, A.m g i j • l (std i) := by
  simp_rw [← map_smul, ← map_sum, ← rep_std]
  refine ⟨fun h g j => (h g _).symm, fun h g v => ?_⟩
  rw [← sum_std v]
  simp only [map_sum, map_smul, h]

variable (B : MatrixRep O J)

theorem maps_matrix [DecidableEq I] (f : Matrix J I ℂ) :
    A.rep.Intertwines B.rep (Matrix.toLin' f) ↔ ∀ g, f * A.m g = B.m g * f := by
  simp_rw [← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_mul]
  exact ⟨fun h g => LinearMap.ext (h g), fun h g v => LinearMap.congr_fun (h g) v⟩

/-- Action on rectangular matrices by conjugation. -/
def matHom (h : RegularGroup O) : RationalRep O (Matrix J I ℂ) :=
  (A.rep.lin B.rep h).transport Matrix.toLin'.symm

theorem matHom_apply (h : RegularGroup O) (g : G) (f : Matrix J I ℂ) :
    A.matHom B h g f = B.m g * f * A.m g⁻¹ := by
  apply Matrix.toLin'.injective
  rw [matHom, RationalRep.transport_apply, LinearEquiv.apply_symm_apply]
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
  rfl

theorem matHom_mem_invariants (h : RegularGroup O) (f : Matrix J I ℂ) :
    f ∈ (A.matHom B h).invariants ↔ ∀ g, f * A.m g = B.m g * f := by
  rw [RationalRep.mem_invariants]
  refine forall_congr' (fun g => ?_)
  rw [matHom_apply]
  constructor
  · intro e
    simpa [Matrix.mul_assoc, ← A.mul] using congrArg (· * A.m g) e.symm
  · intro e
    rw [← e, Matrix.mul_assoc, ← A.mul]
    simp

end MatrixRep

namespace RationalRep

variable (ρ : RationalRep O V) (σ : RationalRep O W)

/-- Character (use in finite dimension). -/
def char (g : G) := LinearMap.trace ℂ V (ρ g)

theorem Intertwines.char {ρ : RationalRep O V} {σ : RationalRep O W} {e : V ≃ₗ[ℂ] W}
    (he : ρ.Intertwines σ e.toLinearMap) (g : G) : σ.char g = ρ.char g := by
  have : σ g = e.conj (ρ g) := by
    ext w
    simpa using (he g (e.symm w)).symm
  unfold RationalRep.char
  rw [this, LinearMap.trace_conj']

theorem char_transport (e : V ≃ₗ[ℂ] W) (g : G) :
    (ρ.transport e).char g = ρ.char g :=
  (ρ.maps_transport e).char g

variable [FiniteDimensional ℂ V]

theorem char_mem : ρ.char ∈ O :=
  IsPolynomial.scalar.mp (ρ.poly_act.map (LinearMap.trace ℂ V))

theorem trace_project (μ : Dual ℂ (G → ℂ)) :
    LinearMap.trace ℂ V (ρ.project μ) = μ ρ.char := by
  have : ρ.project μ = integrate μ ρ.act :=
    LinearMap.ext fun v => integrate_map μ ρ.poly_act (LinearMap.applyₗ v)
  rw [this]
  exact integrate_dual μ ρ.poly_act (LinearMap.trace ℂ V)

def dual (h : RegularGroup O) : RationalRep O (Dual ℂ V) :=
  ρ.lin (trivial O ℂ) h

theorem dual_act (h : RegularGroup O) (g : G) :
    ρ.dual h g = Dual.transpose (ρ g⁻¹) := rfl

theorem maps_dualTensorHomEquiv (h : RegularGroup O) :
    ((ρ.dual h).tensor σ).Intertwines (ρ.lin σ h) (dualTensorHomEquiv ℂ V W).toLinearMap := by
  intro g x
  induction x with
  | tmul l w =>
    ext v
    simp [dual_act, Dual.transpose_apply, lin, conj_apply]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, map_add, ih, ih']

theorem char_dual (h : RegularGroup O) (g : G) : (ρ.dual h).char g = ρ.char g⁻¹ :=
  LinearMap.trace_transpose' (ρ g⁻¹)

variable [FiniteDimensional ℂ W]

theorem char_tensor (g : G) : (ρ.tensor σ).char g = ρ.char g * σ.char g :=
  LinearMap.trace_tensorProduct' (ρ g) (σ g)

theorem char_lin (h : RegularGroup O) (g : G) :
    (ρ.lin σ h).char g = ρ.char g⁻¹ * σ.char g := by
  rw [(ρ.maps_dualTensorHomEquiv σ h).char, char_tensor, char_dual]

end RationalRep

namespace MatrixRep

theorem char_rep (A : MatrixRep O I) (g : G) : A.rep.char g = (A.m g).trace :=
  Matrix.trace_toLin'_eq (A.m g)

theorem char_matHom (A : MatrixRep O I) (B : MatrixRep O J) (h : RegularGroup O) (g : G) :
    (A.matHom B h).char g = (A.m g⁻¹).trace * (B.m g).trace := by
  rw [matHom, RationalRep.char_transport, RationalRep.char_lin, char_rep, char_rep]

end MatrixRep

end

end OAI.RepresentationTheory.Algebraic

/-! Matrix tensor products on finite sets. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

section Many
variable {A : Type} [Fintype A] {I J K : A → Type}

def kron (M : ∀ a, Matrix (I a) (J a) ℂ) :
    Matrix (∀ a, I a) (∀ a, J a) ℂ :=
  Matrix.of fun i j => ∏ a, M a (i a) (j a)

theorem kron_apply (M : ∀ a, Matrix (I a) (J a) ℂ) (i j) :
    kron M i j = ∏ a, M a (i a) (j a) := rfl

theorem kron_one [∀ a, DecidableEq (I a)] [DecidableEq (∀ a, I a)] :
    kron (I := I) (J := I) (fun _ => 1) = 1 := by
  ext i j
  simp only [kron_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]

variable [DecidableEq A]

theorem kron_mul [∀ a, Fintype (J a)] (M : ∀ a, Matrix (I a) (J a) ℂ)
    (N : ∀ a, Matrix (J a) (K a) ℂ) :
    kron (fun a => M a * N a) = kron M * kron N := by
  ext i k
  simp only [kron_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem trace_kron [∀ a, Fintype (I a)] (M : ∀ a, Matrix (I a) (I a) ℂ) :
    (kron M).trace = ∏ a, (M a).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kron_apply, Fintype.prod_sum]

end Many

/-! Pair of matrices via product-index equivalences. -/
variable {I J I' J' K K' : Type}

def reindexedKron (e : I × J ≃ K) (d : I' × J' ≃ K')
    (M : Matrix I I' ℂ) (N : Matrix J J' ℂ) : Matrix K K' ℂ :=
  Matrix.of fun i j => M (e.symm i).1 (d.symm j).1 * N (e.symm i).2 (d.symm j).2

@[simp] theorem reindexedKron_apply (e : I × J ≃ K) (d : I' × J' ≃ K')
    (M : Matrix I I' ℂ) (N : Matrix J J' ℂ) (p q) :
    reindexedKron e d M N (e p) (d q) = M p.1 q.1 * N p.2 q.2 := by simp [reindexedKron]

theorem reindexedKron_one [DecidableEq I] [DecidableEq J] [DecidableEq K] (e : I × J ≃ K) :
    reindexedKron e e 1 1 = 1 := by
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
  obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective q
  by_cases h : i = i' <;> simp [Matrix.one_apply, h]

theorem reindexedKron_mul {I'' J'' K'' : Type} [Fintype I'] [Fintype J'] [Fintype K']
    (e : I × J ≃ K) (d : I' × J' ≃ K') (c : I'' × J'' ≃ K'')
    (M : Matrix I I' ℂ) (N : Matrix J J' ℂ)
    (M' : Matrix I' I'' ℂ) (N' : Matrix J' J'' ℂ) :
    reindexedKron e d M N * reindexedKron d c M' N' = reindexedKron e c (M * M') (N * N') := by
  ext p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := c.surjective q
  rw [Matrix.mul_apply, ← d.sum_comp]
  simp only [reindexedKron_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype I] [Fintype J] [Fintype K] [Fintype I'] [Fintype J'] [Fintype K']

/-- The vector-level tensorator. -/
def fuse (e : I × J ≃ K) : (I → ℂ) ⊗[ℂ] (J → ℂ) ≃ₗ[ℂ] (K → ℂ) :=
  (((Pi.basisFun ℂ I).tensorProduct (Pi.basisFun ℂ J)).reindex e).equivFun

@[simp] theorem fuse_tmul (e : I × J ≃ K) (u : I → ℂ) (v : J → ℂ) (p : I × J) :
    fuse e (u ⊗ₜ[ℂ] v) (e p) = u p.1 * v p.2 := by
  obtain ⟨i, j⟩ := p
  simp [fuse, Basis.equivFun_apply, Basis.tensorProduct_repr_tmul_apply, mul_comm]

theorem fuse_matrix (e : I × J ≃ K) (d : I' × J' ≃ K')
    (M : Matrix I I' ℂ) (N : Matrix J J' ℂ)
    (v : (I' → ℂ) ⊗[ℂ] (J' → ℂ)) [DecidableEq I'] [DecidableEq J'] [DecidableEq K'] :
    fuse e ((TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' N)) v) =
      Matrix.toLin' (reindexedKron e d M N) (fuse d v) := by
  induction v with
  | add _ _ ih ih' => rw [map_add, map_add, map_add, map_add, ih, ih']
  | tmul u v =>
    ext k
    obtain ⟨p, rfl⟩ := e.surjective k
    rw [TensorProduct.map_tmul, fuse_tmul]
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    conv_rhs => rw [← d.sum_comp]
    simp only [Finset.mul_sum, Fintype.sum_prod_type, reindexedKron_apply, fuse_tmul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem maps_fuse {G : Type} [Group G] {O : CoordinateRing G} (e : I × J ≃ K)
    (A : MatrixRep O I) (B : MatrixRep O J) (C : MatrixRep O K)
    (h : ∀ g, C.m g = reindexedKron e e (A.m g) (B.m g)) :
    (A.rep.tensor B.rep).Intertwines C.rep (fuse e).toLinearMap := by
  intro g v
  rw [RationalRep.tensor_act, A.rep_act, B.rep_act, C.rep_act, h]
  exact fuse_matrix _ _ _ _ _

end

end OAI.RepresentationTheory.Algebraic
