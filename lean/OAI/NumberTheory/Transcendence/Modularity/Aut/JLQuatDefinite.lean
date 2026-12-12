module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLTower
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatBase

/-!
# Definite quaternion algebras and their finite adelic group

This is the interface for the quaternion arithmetic used for our
definite Jacquet–Langlands comparison.

A `Definite S` is given by an explicit presentation as a definite
quaternion algebra over ℚ (Mathlib), and explicit local splittings
or nonsplit identifications at the finite places.
`Definite.Theory` is an assembly node.
-/

@[expose] public section
noncomputable section

open QuaternionAlgebra Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.Transcendence.Modularity

variable (S : Finset Nat.Primes)

/-- Product of the nonsplit quaternion groups at the primes in S. -/
abbrev DR := (q : ↥S) → Dq q

/-- Multiplicative finite adeles of a definite quaternion algebra
with ramification set S (and chosen local splittings). -/
abbrev DAd := R.away GLq.K (S : Set _) × DR S

namespace DAd

def split (q : Nat.Primes) : DAd S →* GLq q :=
  (R.eval GLq.K q).comp ((R.away GLq.K (S : Set _)).subtype.comp (MonoidHom.fst ..))

@[simp] theorem split_apply (q : Nat.Primes) (x : DAd S) : split S q x = x.1.val q :=
  R.eval_apply _ _ _

@[fun_prop] theorem continuous_split (q : Nat.Primes) : Continuous (split S q) :=
  (R.continuous_eval GLq.K q).comp (continuous_subtype_val.comp continuous_fst)

def ram (q : Nat.Primes) (h : q ∈ S) : DAd S →* Dq q where
  toFun x := x.2 ⟨q,h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem ram_apply (q : Nat.Primes) (h : q ∈ S) (x : DAd S) :
    ram S q h x = x.2 ⟨q,h⟩ := rfl

@[fun_prop] theorem continuous_ram (q : Nat.Primes) (h : q ∈ S) :
    Continuous (ram S q h) := (continuous_apply _).comp continuous_snd

end DAd

/-- A definite algebra with reduced-norm-compatible local
identifications, integral almost everywhere on each rational element. -/
structure Definite where
  a : ℚ
  b : ℚ
  a_neg : a < 0
  b_neg : b < 0
  split (q : Nat.Primes) (h : q ∉ S) : ℍ[ℚ,a,b] →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ_[q]
  ram (q : Nat.Primes) (h : q ∈ S) : ℍ[ℚ,a,b] →ₐ[ℚ] Dq.Alg q
  split_det q h x : (split q h x).det = ((QA.nrd x : ℚ) : ℚ_[q])
  ram_nrd q h x : QA.nrd (ram q h x) = ((QA.nrd x : ℚ) : ℚ_[q])
  split_dense q h : DenseRange (split q h)
  ram_dense q h : DenseRange (ram q h)
  eventually_int x : ∀ᶠ q in cofinite, ∀ h i j, ‖split q h x i j‖ ≤ 1

namespace Definite

variable {S} (D : Definite S)

abbrev A := ℍ[ℚ,D.a,D.b]

/-- Reduced norm as a group homomorphism. -/
def nrd : D.Aˣ →* ℚˣ := Units.map QA.nrd.toMonoidHom

end Definite

namespace QA

theorem nrd_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (ha : a < 0) (hb : b < 0)
    {x : ℍ[K,a,b]} (hx : x ≠ 0) : 0 < nrd x := by
  have aux (c u v : K) (hc : c < 0) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ u - c*v ∧ (u - c*v ≤ 0 → u = 0 ∧ v = 0) := by
    have hn : c*v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le hv
    refine ⟨sub_nonneg.mpr (hn.trans hu), fun h => ?_⟩
    have hh := sub_nonpos.mp h
    exact ⟨(hh.trans hn).antisymm hu, (mul_eq_zero.mp (hn.antisymm (hu.trans hh))).resolve_left hc.ne⟩
  rw [nrd_def]
  have h₁ := aux _ _ _ ha (sq_nonneg x.re) (sq_nonneg x.imI)
  have h₂ := aux _ _ _ ha (sq_nonneg x.imJ) (sq_nonneg x.imK)
  by_contra! h
  obtain ⟨h₃,h₄⟩ := (aux _ _ _ hb h₁.1 h₂.1).2 h
  obtain ⟨hr,hi⟩ := h₁.2 h₃.le
  obtain ⟨hj,hk⟩ := h₂.2 h₄.le
  simp only [sq_eq_zero_iff] at hr hi hj hk
  exact hx (QuaternionAlgebra.ext hr hi hj hk)

end QA

namespace Definite

variable {S} (D : Definite S)

theorem nrd_pos (x : D.Aˣ) : 0 < (D.nrd x : ℚ) :=
  QA.nrd_pos D.a_neg D.b_neg x.ne_zero

theorem isUnit {x : D.A} (hx : x ≠ 0) : IsUnit x :=
  (QA.isUnit_iff _).mpr ((isUnit_iff_ne_zero).mpr
    (QA.nrd_pos D.a_neg D.b_neg hx).ne')

private theorem alg_injective {A : Type*} [Ring A] [Nontrivial A] [Algebra ℚ A]
    (f : D.A →ₐ[ℚ] A) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr (fun _ h => by_contra fun hx => ((D.isUnit hx).map f).ne_zero h)

theorem split_injective (q h) : Function.Injective (D.split q h) := D.alg_injective _
theorem ram_injective (q h) : Function.Injective (D.ram q h) := D.alg_injective _

def splitU (q : Nat.Primes) (h : q ∉ S) : D.Aˣ →* GLq q :=
  Units.map (D.split q h).toMonoidHom

def ramU (q : Nat.Primes) (h : q ∈ S) : D.Aˣ →* Dq q :=
  Units.map (D.ram q h).toMonoidHom

theorem splitU_injective (q h) : Function.Injective (D.splitU q h) :=
  Units.map_injective (D.split_injective q h)

theorem ramU_injective (q h) : Function.Injective (D.ramU q h) :=
  Units.map_injective (D.ram_injective q h)

private theorem units_dense {A : Type*} [Ring A] [Nontrivial A] [Algebra ℚ A]
    [TopologicalSpace A] (ho : IsOpenEmbedding (Units.val : Aˣ → _))
    (f : D.A →ₐ[ℚ] A) (hf : DenseRange f) :
    DenseRange (Units.map f.toMonoidHom) := by
  intro y
  rw [mem_closure_iff]
  intro V hopen hy
  obtain ⟨x, z, hz, hx⟩ := hf.exists_mem_open (ho.isOpenMap V hopen)
    (Set.Nonempty.image _ ⟨y, hy⟩)
  have hx0 : x ≠ 0 := fun h => z.ne_zero (by rw [hx,h,map_zero])
  exact ⟨z, hz, (D.isUnit hx0).unit, Units.ext hx.symm⟩

theorem splitU_dense (q h) : DenseRange (D.splitU q h) :=
  D.units_dense (GLq.val_openEmbedding q) _ (D.split_dense q h)

theorem ramU_dense (q h) : DenseRange (D.ramU q h) :=
  D.units_dense QA.openEmbedding_val _ (D.ram_dense q h)

@[simp] theorem splitU_val (q h) (x : D.Aˣ) : (D.splitU q h x).val = D.split q h x := rfl
@[simp] theorem ramU_val (q h) (x : D.Aˣ) : (D.ramU q h x).val = D.ram q h x := rfl

theorem splitU_det (q h) (x : D.Aˣ) : ((D.splitU q h x).det).val = (D.nrd x).val :=
  D.split_det q h x
theorem ramU_nrd (q h) (x : D.Aˣ) : (Dq.nrd q (D.ramU q h x)).val = (D.nrd x).val :=
  D.ram_nrd q h x

private def splitAll (q : Nat.Primes) : D.Aˣ →* GLq q :=
  if h : q ∉ S then D.splitU q h else 1

private theorem splitAll_int (x : D.Aˣ) :
    ∀ᶠ q in cofinite, D.splitAll q x ∈ GLq.K q := by
  filter_upwards [D.eventually_int x, GLq.eventually_eq (D.nrd x).ne_zero] with q h k
  unfold splitAll
  split
  · rw [GLq.mem_K, D.splitU_det]
    exact ⟨h _,k⟩
  · exact (GLq.K q).one_mem

private def fullAway : D.Aˣ →* GLAd where
  toFun x := ⟨fun q => D.splitAll q x, D.splitAll_int x⟩
  map_one' := RestrictedProduct.ext _ _ (fun q => map_one (D.splitAll q))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q => map_mul (D.splitAll q) x y)

/-- Diagonal away from the ramified primes. -/
@[no_expose] def away : D.Aˣ →* R.away GLq.K (S : Set _) :=
  D.fullAway.codRestrict _ (fun x => (R.mem_away ..).mpr (fun q h => by
    change D.splitAll q x = 1
    rw [splitAll,dite_eq_right (not_not.mpr (show q ∈ S from h))]; rfl))

theorem away_apply (x : D.Aˣ) (q) (h : q ∉ S) :
    (D.away x).val q = D.splitU q h x := by
  change D.splitAll q x = _
  rw [splitAll,dite_eq_left h]

/-- Diagonal on rational points. -/
def diag : D.Aˣ →* DAd S where
  toFun x := (D.away x, (fun q => D.ramU q q.property x))
  map_one' := Prod.ext (map_one D.away) (funext fun q => map_one (D.ramU q q.property))
  map_mul' x y := Prod.ext (map_mul D.away x y) (funext fun q => map_mul (D.ramU q q.property) x y)

@[simp] theorem diag_fst (x : D.Aˣ) : (D.diag x).1 = D.away x := rfl
@[simp] theorem diag_snd (x : D.Aˣ) (q : ↥S) : (D.diag x).2 q = D.ramU q q.property x := rfl

theorem split_diag (q) (h : q ∉ S) (x : D.Aˣ) :
    DAd.split S q (D.diag x) = D.splitU q h x := by
  rw [DAd.split_apply, D.diag_fst, D.away_apply _ _ h]

theorem ram_diag (q) (h : q ∈ S) (x : D.Aˣ) :
    DAd.ram S q h (D.diag x) = D.ramU q h x := rfl

def Γ : Subgroup (DAd S) := D.diag.range

theorem diag_mem (x : D.Aˣ) : D.diag x ∈ D.Γ := ⟨x,rfl⟩

theorem away_injective : Function.Injective D.away := by
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset S
  intro x y e
  apply D.splitU_injective q hq
  rw [← D.away_apply, ← D.away_apply, e]

theorem diag_injective : Function.Injective D.diag :=
  fun _ _ h => D.away_injective (congrArg Prod.fst h)

theorem split_injOn (q) (h : q ∉ S) : Set.InjOn (DAd.split S q) D.Γ := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
  rw [D.split_diag _ h, D.split_diag _ h] at e
  rw [D.splitU_injective q h e]

theorem ram_injOn (q) (h : q ∈ S) : Set.InjOn (DAd.ram S q h) D.Γ := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
  rw [D.ram_diag, D.ram_diag] at e
  rw [D.ramU_injective q h e]

private theorem center_transfer {G H : Type*} [Group G] [Group H] [TopologicalSpace H]
    [T2Space H] [ContinuousMul H]
    {f : G →* H} (hi : Function.Injective f) (hd : DenseRange f) (x : G) :
    f x ∈ Subgroup.center H ↔ x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h y
    exact hi (by rw [map_mul,map_mul]; exact h _)
  · intro h y
    refine hd.induction_on (p := fun z => z * f x = f x * z) y
      (isClosed_eq (continuous_id.mul continuous_const)
        (continuous_const.mul continuous_id)) ?_
    intro a; rw [← map_mul, ← map_mul, h]

theorem ramU_center (q h) (x : D.Aˣ) :
    D.ramU q h x ∈ Subgroup.center _ ↔ x ∈ Subgroup.center _ :=
  center_transfer (D.ramU_injective q h) (D.ramU_dense q h) x

theorem splitU_center (q h) (x : D.Aˣ) :
    D.splitU q h x ∈ Subgroup.center _ ↔ x ∈ Subgroup.center _ :=
  center_transfer (D.splitU_injective q h) (D.splitU_dense q h) x

theorem diag_center (x : D.Aˣ) :
    D.diag x ∈ Subgroup.center _ ↔ x ∈ Subgroup.center _ := by
  constructor
  · intro hx
    refine Subgroup.mem_center_iff.mpr (fun y => D.diag_injective ?_)
    rw [map_mul,map_mul]; exact Subgroup.mem_center_iff.mp hx _
  · intro hx
    refine Subgroup.mem_center_iff.mpr (fun y => Prod.ext (Subtype.ext ?_) (funext ?_))
    · apply RestrictedProduct.ext
      intro q
      change y.1.val q * (D.away x).val q = (D.away x).val q * _
      by_cases h : q ∈ S
      · rw [(R.mem_away ..).mp (D.away x).property q h, mul_one, one_mul]
      rw [D.away_apply x q h]
      exact Subgroup.mem_center_iff.mp ((D.splitU_center q h _).mpr hx) _
    · intro q
      exact Subgroup.mem_center_iff.mp ((D.ramU_center q q.property _).mpr hx) (y.2 q)

theorem ram_center (q h) {x : DAd S} (hx : x ∈ D.Γ) :
    DAd.ram S q h x ∈ Subgroup.center _ ↔ x ∈ Subgroup.center _ := by
  obtain ⟨x,rfl⟩ := hx
  rw [D.ram_diag,D.ramU_center,D.diag_center]

/-- The arithmetic theory needed for clients of JL:
existence, compactness, and a recognition criterion when there is
one finite ramified place (recognizing a definite algebra from
splittings outside it). -/
class Theory : Prop where
  nonempty {S : Finset Nat.Primes} (h : Odd S.card) : Nonempty (Definite S)
  lattice {S : Finset Nat.Primes} (D : Definite S) : JL.UnifLat D.Γ
  recognize (E : Type) [Ring E] [Algebra ℚ E] (q : Nat.Primes)
      (deg : E → ℚ)
      (s : (p : Nat.Primes) → p ≠ q → (E →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ_[p]))
      (noncomm : ∃ x y : E, x*y ≠ y*x)
      (pos : ∀ x : E, x ≠ 0 → 0 < deg x)
      (det : ∀ p h x, (s p h x).det = deg x)
      (int : ∀ x, ∀ᶠ p in cofinite, ∀ h i j, ‖s p h x i j‖ ≤ 1) :
    ∃ (D : Definite {q}) (e : E ≃ₐ[ℚ] D.A),
      (∀ x, QA.nrd (e x) = deg x) ∧
      ∀ p (h : p ≠ q) x, D.split p (by simpa using h) (e x) = s p h x

theorem lattice [Theory] : JL.UnifLat D.Γ := Theory.lattice D

end Definite

namespace Dq

variable (q : Nat.Primes)

theorem co_U : (U q).IsCO := ⟨compact_U q, open_U q⟩

theorem co_filtration (n : ℕ) : (filtration q n).IsCO :=
  ⟨filtration_compact q n, filtration_open q n⟩

end Dq

end OAI.NumberTheory.Transcendence.Modularity
