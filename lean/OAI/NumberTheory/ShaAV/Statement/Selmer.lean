module

public import OAI.NumberTheory.ShaAV.Statement.Finiteness
public import OAI.NumberTheory.ShaAV.Statement.SelmerAlgebra
public import Mathlib.Algebra.Colimit.Module


@[expose] public section

noncomputable section

namespace SAV

namespace AbVar

variable {k : Type} [Field k] (A : AbVar k)
variable (K : Type) [Field K] [Algebra k K]

/-- Cocycles with coefficients in A[n]. -/
def Zn (n : ℕ) : AddSubgroup (A.Z K) where
  carrier := {z | n • z = 0}
  zero_mem' := smul_zero _
  add_mem' h h' := (smul_add _ _ _).trans (by rw [h, h', add_zero])
  neg_mem' h := (smul_neg _ _).trans (by rw [h, neg_zero])

/-- Coboundaries of points of A[n]. -/
def Bn (n : ℕ) : AddSubgroup (A.Zn K n) where
  carrier := {z | ∃ Q, n • Q = 0 ∧ A.d K Q = z.val}
  zero_mem' := ⟨0, smul_zero _, (A.d K).map_zero⟩
  add_mem' := by
    rintro _ _ ⟨Q, hQ, eQ⟩ ⟨R, hR, eR⟩
    exact ⟨Q + R, by rw [smul_add, hQ, hR, add_zero], by rw [map_add, eQ, eR]; rfl⟩
  neg_mem' := by
    rintro _ ⟨Q, hQ, eQ⟩
    exact ⟨-Q, by rw [smul_neg, hQ, neg_zero], by rw [map_neg, eQ]; rfl⟩

/-- H¹(K,A[n]). -/
def Hn (n : ℕ) := A.Zn K n ⧸ A.Bn K n

instance (n : ℕ) : AddCommGroup (A.Hn K n) :=
  inferInstanceAs <| AddCommGroup (A.Zn K n ⧸ A.Bn K n)

def mkHn (n : ℕ) : A.Zn K n →+ A.Hn K n :=
  QuotientAddGroup.mk' _

theorem mkHn_surjective (n : ℕ) : Function.Surjective (A.mkHn K n) :=
  QuotientAddGroup.mk'_surjective _

variable {K} {L : Type} [Field L] [Algebra k L] {n m : ℕ}

def resZn (f : Lift k K L) (n : ℕ) : A.Zn K n →+ A.Zn L n :=
  ((A.resZ f).comp (A.Zn K n).subtype).codRestrict _ (fun z => by
    change n • A.resZ f z.val = 0
    rw [← map_nsmul, show n • z.val = 0 from z.property, map_zero])

def resHn (f : Lift k K L) (n : ℕ) : A.Hn K n →+ A.Hn L n :=
  QuotientAddGroup.map _ _ (A.resZn f n) (by
    rintro z ⟨Q, hQ, eQ⟩
    exact ⟨_, by rw [← map_nsmul, hQ, map_zero], (A.resZ_d f Q).symm.trans (congrArg _ eQ)⟩)

variable (K)

theorem killed {G : Type} [AddCommGroup G] (h : n ∣ m) {x : G} (hx : n • x = 0) :
    m • x = 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [mul_comm, mul_smul, hx, smul_zero]

def incZn (h : n ∣ m) : A.Zn K n →+ A.Zn K m :=
  AddSubgroup.inclusion (fun _ hz => killed h hz)

/-- Inclusion on coefficients. -/
def incHn (h : n ∣ m) : A.Hn K n →+ A.Hn K m :=
  QuotientAddGroup.map _ _ (A.incZn K h) (by
    rintro z ⟨Q, hQ, eQ⟩
    exact ⟨Q, killed h hQ, eQ⟩)

theorem incHn_res (f : Lift k K L) (h : n ∣ m) (x : A.Hn K n) :
    A.incHn L h (A.resHn f n x) = A.resHn f m (A.incHn K h x) := by
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K _ x
  rfl

/-- Inclusion into geometric points. -/
def toGeom : A.Point K →+ A.Point (AlgebraicClosure K) :=
  A.map (IsScalarTower.toAlgHom k K (AlgebraicClosure K))

/-- `x` is the Kummer class of `P`, represented by the cocycle σ ↦ σ Q − Q
for an n-division point Q of P. -/
def IsKummer (n : ℕ) (P : A.Point K) (x : A.Hn K n) : Prop :=
  ∃ Q, n • Q = A.toGeom K P ∧
    ∃ z : A.Zn K n, A.d K Q = z.val ∧ A.mkHn K n z = x

theorem isKummer_zero (n : ℕ) : A.IsKummer K n 0 0 :=
  ⟨0, by simp, 0, (A.d K).map_zero, (A.mkHn K n).map_zero⟩

variable {A K}

theorem IsKummer.add {P P' : A.Point K} {x x' : A.Hn K n}
    (h : A.IsKummer K n P x) (h' : A.IsKummer K n P' x') :
    A.IsKummer K n (P + P') (x + x') := by
  obtain ⟨Q, hQ, z, eQ, rfl⟩ := h
  obtain ⟨R, hR, z', eR, rfl⟩ := h'
  exact ⟨Q + R, by rw [smul_add, hQ, hR, map_add], z + z',
    by rw [map_add, eQ, eR]; rfl, map_add _ _ _⟩

theorem IsKummer.neg {P : A.Point K} {x : A.Hn K n} (h : A.IsKummer K n P x) :
    A.IsKummer K n (-P) (-x) := by
  obtain ⟨Q, hQ, z, eQ, rfl⟩ := h
  exact ⟨-Q, by rw [smul_neg, hQ, map_neg], -z, by rw [map_neg, eQ]; rfl, map_neg _ _⟩

theorem IsKummer.inc {P : A.Point K} {x : A.Hn K n} (h : A.IsKummer K n P x)
    {s : ℕ} (e : m = s * n) :
    A.IsKummer K m (s • P) (A.incHn K (e.symm ▸ dvd_mul_left n s) x) := by
  obtain ⟨Q, hQ, z, eQ, rfl⟩ := h
  have hd : n ∣ m := e.symm ▸ dvd_mul_left n s
  exact ⟨Q, by rw [e, mul_smul, hQ, map_nsmul], A.incZn K hd z, eQ, rfl⟩

variable (A K) [NumberField K]

/-- Selmer group with the local Kummer conditions at all places. -/
def Sel (n : ℕ) : AddSubgroup (A.Hn K n) where
  carrier := {x | ∀ v : Place K, ∃ P, A.IsKummer v.Completion n P (A.resHn (v.lift k) n x)}
  zero_mem' v := by rw [map_zero]; exact ⟨_, A.isKummer_zero _ _⟩
  add_mem' h h' v := by
    rw [map_add]
    obtain ⟨_, h⟩ := h v
    obtain ⟨_, h'⟩ := h' v
    exact ⟨_, h.add h'⟩
  neg_mem' h v := by
    rw [map_neg]
    obtain ⟨_, h⟩ := h v
    exact ⟨_, h.neg⟩

variable (p : ℕ)

/-- Transition from level p^i to p^j. -/
def transition (i j : ℕ) (h : i ≤ j) : A.Sel K (p ^ i) →+ A.Sel K (p ^ j) :=
  ((A.incHn K (pow_dvd_pow p h)).comp (A.Sel K _).subtype).codRestrict _ (fun x v => by
    obtain ⟨P, hP⟩ := x.property v
    change ∃ _, A.IsKummer _ _ _ (A.resHn _ _ (A.incHn _ _ _))
    rw [← incHn_res]
    exact ⟨_, hP.inc (show p ^ j = p ^ (j - i) * p ^ i by rw [← pow_add, Nat.sub_add_cancel h])⟩)

instance : DirectedSystem (fun i => A.Sel K (p ^ i))
    (fun i j h => A.transition K p i j h) where
  map_self {i} x := by
    apply Subtype.ext
    change A.incHn K _ x.val = x.val
    obtain ⟨z, hz⟩ := A.mkHn_surjective K _ x.val
    rw [← hz]
    rfl
  map_map {k' j i} h h' x := by
    apply Subtype.ext
    change A.incHn K (pow_dvd_pow p h') (A.incHn K _ x.val) = A.incHn K _ x.val
    obtain ⟨z, hz⟩ := A.mkHn_surjective K _ x.val
    rw [← hz]
    rfl

/-- The p∞ Selmer group. -/
def SelInf :=
  AddCommGroup.DirectLimit (fun i => A.Sel K (p ^ i)) (A.transition K p)

instance : AddCommGroup (A.SelInf K p) :=
  inferInstanceAs <| AddCommGroup
    (AddCommGroup.DirectLimit (fun i => A.Sel K (p ^ i)) (A.transition K p))

def ofLevel (i : ℕ) : A.Sel K (p ^ i) →+ A.SelInf K p :=
  AddCommGroup.DirectLimit.of (fun i => A.Sel K (p ^ i)) (A.transition K p) i

open scoped TensorProduct
open Selmer

/-- A map on the tensor product satisfies the Kummer formula if it sends
`p^(-i) ⊗ P` to the class coming from the level p^i Kummer class of P.
Includes existence of such classes in the level Selmer group. -/
def KummerFormula [Fact p.Prime] (κ : QpZp p ⊗[ℤ] A.Point K →+ A.SelInf K p) : Prop :=
  ∀ i P, ∃ x : A.Sel K (p ^ i), A.IsKummer K (p ^ i) P x.val ∧
    κ (basic p i ⊗ₜ[ℤ] P) = A.ofLevel K p i x

/-- The Galois action on SelInf is characterized on finite-level classes:
for σ ∈ Aut(K/k), extend σ to the algebraic closure (any lift will do), and
transport cocycles with this lift. -/
def GaloisFormula (ρ : Gal(K/k) →* AddMonoid.End (A.SelInf K p)) : Prop :=
  ∀ (σ : Gal(K/k)) (f : Lift k K K), f.base = σ.toAlgHom → ∀ i (x : A.Sel K (p ^ i)),
    ∃ y : A.Sel K (p ^ i), y.val = A.resHn f _ x.val ∧
      ρ σ (A.ofLevel K p i x) = A.ofLevel K p i y

end AbVar

open scoped TensorProduct
open Selmer

def Corollary1_10 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K] (p : ℕ) [Fact p.Prime],
    let S := A.SelInf K p
    let M := A.Point K
    Module.Finite ℤ M ∧
    (∀ x : S, ∃ n : ℕ, p ^ n • x = 0) ∧
    (∃! κ, A.KummerFormula K p κ) ∧
    (∃! ρ, A.GaloisFormula K p ρ) ∧
    ∀ κ ρ, A.KummerFormula K p κ → A.GaloisFormula K p ρ →
      Function.Injective κ ∧
      IsGreatest {H | IsDivisible H} κ.range ∧
      Finite (S ⧸ κ.range) ∧
      corank p S = Module.rank ℤ M ∧
      ∃ e : ℚ_[p] ⊗[ℤ] M ≃ₗ[ℚ_[p]] Vp p S,
        (∀ (q : ℚ_[p]) (P : M), e (q ⊗ₜ[ℤ] P) = q ⊗ₜ[ℤ_[p]] pointTate κ P) ∧
        ∀ (σ : Gal(K/k)) v, Vp.map p (ρ σ) (e v) =
          e ((A.map σ.toAlgHom).toIntLinearMap.baseChange ℚ_[p] v)

end SAV
