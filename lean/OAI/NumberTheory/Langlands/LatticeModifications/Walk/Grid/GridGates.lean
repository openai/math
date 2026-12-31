module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Truncated degree operators on blocks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid

variable (Λ : Type*) [Semiring Λ] (d : ℕ)

/-- Projection onto degrees < i. -/
def low (i : ℕ) : Matrix (Fin d) (Fin d) Λ :=
  Matrix.diagonal fun x => if x.val < i then 1 else 0

def dropDeg (i : ℕ) : Matrix (Fin d) (Fin d) Λ :=
  Matrix.of fun x y => if x.val+i = y.val then 1 else 0

def raiseDeg (i : ℕ) : Matrix (Fin d) (Fin d) Λ :=
  Matrix.of fun x y => if x.val = y.val+i then 1 else 0

variable {Λ d}

lemma low_mul (i) (A : Matrix (Fin d) (Fin d) Λ) (x y) :
    (low Λ d i * A) x y = if x.val < i then A x y else 0 := by
  simp [low]

lemma mul_low (i) (A : Matrix (Fin d) (Fin d) Λ) (x y) :
    (A * low Λ d i) x y = if y.val < i then A x y else 0 := by
  simp [low]

lemma mul_raise {I : Type*} (A : Matrix I (Fin d) Λ) (i) (x y) :
    (A * raiseDeg Λ d i) x y = if h : y.val+i<d then A x ⟨y.val+i,h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨y.val+i,h⟩ : Fin d)]
    · simp [raiseDeg]
    · intro z _ hz
      have ne : z.val ≠ y.val+i := fun e => hz (Fin.ext e)
      simp [raiseDeg, ne]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro z _
    have ne : z.val ≠ y.val+i := by omega
    simp [raiseDeg, ne]

lemma mul_drop {I : Type*} (A : Matrix I (Fin d) Λ) (i) (x y) :
    (A * dropDeg Λ d i) x y =
      if i ≤ y.val then A x ⟨y.val-i,by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨y.val-i,by omega⟩ : Fin d)]
    · simp [dropDeg, h]
    · intro z _ hz
      have ne : z.val+i ≠ y.val := by intro e; apply hz; ext; simp; omega
      simp [dropDeg, ne]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro z _
    have ne : z.val+i ≠ y.val := by omega
    simp [dropDeg, ne]

variable (Λ d)

lemma low_zero : low Λ d 0 = 0 := by simp [low]
lemma low_top : low Λ d d = 1 := by simp [low]

lemma low_id {i j : ℕ} (h : i ≤ j) :
    low Λ d j * low Λ d i = low Λ d i := by
  ext x y
  rw [low_mul]
  split
  · rfl
  rw [low, Matrix.diagonal_apply]
  split_ifs <;> first | rfl | omega

lemma low_drop (i j) :
    low Λ d (j-i) * (dropDeg Λ d i * low Λ d j) = dropDeg Λ d i * low Λ d j := by
  ext x y
  rw [low_mul, mul_low, dropDeg, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

lemma low_raise (i j) :
    low Λ d (j+i) * (raiseDeg Λ d i * low Λ d j) = raiseDeg Λ d i * low Λ d j := by
  ext x y
  rw [low_mul, mul_low, raiseDeg, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

set_option backward.isDefEq.respectTransparency.types false in
lemma drop_raise (i) :
    dropDeg Λ d i * raiseDeg Λ d i = low Λ d (d-i) := by
  ext x y
  rw [mul_raise, low, Matrix.diagonal_apply]
  simp only [dropDeg, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

set_option backward.isDefEq.respectTransparency.types false in
lemma low_add_raise_drop (i) :
    low Λ d i + raiseDeg Λ d i * dropDeg Λ d i = 1 := by
  ext x y
  rw [Matrix.add_apply, mul_drop, low, Matrix.diagonal_apply, Matrix.one_apply]
  simp only [raiseDeg, Matrix.of_apply]
  split_ifs <;> first | exact zero_add _ | exact add_zero _ | omega

end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
end
end

/-! # Amplifying gates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid

section
variable {A B : Type*} [Semiring A] [Semiring B]

def unitMap (f : A →+* B) : Aˣ →* Bˣ := Units.map f.toMonoidHom

lemma unitMap_val (f : A →+* B) (u : Aˣ) : (unitMap f u : B) = f u := rfl
lemma unitMap_inv (f : A →+* B) (u : Aˣ) :
    ((unitMap f u)⁻¹ : Bˣ) = unitMap f (u⁻¹) := (map_inv ..).symm

def changeBy (u : Aˣ) : A →+* A where
  toFun a := ↑u * a * ↑u⁻¹
  map_one' := by simp
  map_zero' := by simp
  map_add' := by intros; rw [mul_add, add_mul]
  map_mul' := by
    intro a b
    simp only [mul_assoc, Units.inv_mul_cancel_left]

lemma changeBy_apply (u : Aˣ) (a : A) : changeBy u a = ↑u * a * ↑u⁻¹ := rfl

lemma map_changeBy (f : A →+* B) (u : Aˣ) (a : A) :
    f (changeBy u a) = changeBy (unitMap f u) (f a) := by
  rw [changeBy_apply, changeBy_apply, map_mul, map_mul, unitMap_inv, unitMap_val, unitMap_val]

lemma changeBy_fixed (u : Aˣ) (a : A) (h : Commute (u : A) a) :
    changeBy u a = a := by rw [changeBy_apply, h.eq, Units.mul_inv_cancel_right]
end

variable {Λ X I J : Type*} [CommRing Λ]
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (e : X ≃ I × J)

def blocks : (J → Matrix I I Λ) →+* Matrix X X Λ :=
  (Matrix.reindexRingEquiv Λ e.symm).toRingHom.comp (Matrix.blockDiagonalRingHom ..)

def amp : Matrix I I Λ →+* Matrix X X Λ :=
  (blocks e).comp (Pi.constRingHom ..)

lemma blocks_apply (M : J → Matrix I I Λ) (x y) :
    blocks e M x y = if (e x).2 = (e y).2 then M (e x).2 (e x).1 (e y).1 else 0 :=
  Matrix.blockDiagonal_apply M (e x) (e y)

lemma amp_apply (M : Matrix I I Λ) (x y) :
    amp e M x y = if (e x).2 = (e y).2 then M (e x).1 (e y).1 else 0 :=
  blocks_apply e (fun _ => M) x y

lemma blocks_diagonal (d : J → I → Λ) :
    blocks e (fun j => Matrix.diagonal (d j)) = Matrix.diagonal (fun x => d (e x).2 (e x).1) := by
  ext x y
  rw [blocks_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x=y
  · subst y; simp
  rw [ite_eq_right h]
  split
  next k =>
    rw [ite_eq_right (fun l => h (e.injective (Prod.ext l k)))]
  rfl

lemma amp_diagonal (d : I → Λ) :
    amp e (Matrix.diagonal d) = Matrix.diagonal (fun x => d (e x).1) :=
  blocks_diagonal e (fun _ => d)

lemma diagonal_commute {d : X → Λ} {M : Matrix X X Λ}
    (h : ∀ x y, M x y ≠ 0 → d x = d y) : Commute M (Matrix.diagonal d) := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hz : M x y = 0
  · simp [hz]
  rw [h x y hz, mul_comm]

lemma blocks_commute (M : J → Matrix I I Λ) {d : X → Λ}
    (h : ∀ x y, (e x).2 = (e y).2 → d x = d y) :
    Commute (blocks e M) (Matrix.diagonal d) := by
  refine diagonal_commute fun x y nz => h x y ?_
  by_contra k
  exact nz (by rw [blocks_apply, ite_eq_right k])

lemma amp_mul_amp (f : X ≃ J × I) (hf : ∀ x, f x = (e x).swap)
    (M : Matrix I I Λ) (N : Matrix J J Λ) (x y) :
    (amp e M * amp f N) x y = M (e x).1 (e y).1 * N (f x).1 (f y).1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm ((e y).1,(e x).2))]
  · simp [amp_apply, hf]
  · intro z _ hz
    simp only [amp_apply, hf, Prod.snd_swap]
    split
    next k =>
      have ne : (e z).1 ≠ (e y).1 :=
        fun l => hz (e.eq_symm_apply.mpr (Prod.ext l k.symm))
      rw [ite_eq_right ne, mul_zero]
    exact zero_mul _
  · simp

lemma amp_commute (M : Matrix I I Λ) (N : Matrix J J Λ) :
    Commute (amp e M) (amp (e.trans (Equiv.prodComm ..)) N) := by
  ext x y
  rw [amp_mul_amp _ _ (fun _ => rfl), amp_mul_amp _ _ (fun _ => rfl), mul_comm]

lemma diagonal_pow (d : X → Λ) (k : ℕ) :
    Matrix.diagonal d ^ k = Matrix.diagonal (fun x => d x ^ k) :=
  (map_pow (Matrix.diagonalRingHom X Λ) d k).symm

omit [Fintype X] in
lemma sum_diagonal {B : Type*} [Fintype B] (d : B → X → Λ) :
    ∑ i, Matrix.diagonal (d i) = Matrix.diagonal (fun x => ∑ i, d i x) := by
  ext x y
  by_cases h : x=y
  · subst y; simp [Matrix.sum_apply]
  simp [Matrix.sum_apply, h]

end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
end
end

/-! # Block polynomial basis -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid

variable {Λ Y : Type} [CommRing Λ] [Fintype Y] [DecidableEq Y]

structure PolyBasis (K : Type) [Fintype K] [DecidableEq K] (s : Y → Λˣ) (d t : ℕ) where
  /-- Number of superblocks. -/
  n : ℕ
  chart : Y ≃ Fin d × (K × Fin n)
  /-- Polynomial degree to values. -/
  V : (Matrix Y Y Λ)ˣ
  comm (g : Y → Λ) (hg : ∀ x y, (chart x).2 = (chart y).2 → g x = g y) :
    Commute (V : Matrix Y Y Λ) (Matrix.diagonal g)
  step (i : ℕ) (hi : i < d) :
    Matrix.diagonal (fun x => (s x : Λ)) * changeBy V (amp chart (low Λ d i)) =
      changeBy V (amp chart (raiseDeg Λ d 1)) * changeBy V (amp chart (low Λ d i))
  interp (g : Y → Λ) (u : Fin n) :
    ∃ c : Fin t → Λ, ∀ x : Y, (chart x).2.2 = u →
      g x = ∑ j : Fin t, (s x : Λ)^j.val * c j

variable {K : Type} [Fintype K] [DecidableEq K] {d t : ℕ}
  {s : Y → Λˣ} (hs : ∀ x y : Y, x ≠ y → IsUnit ((s x : Λ)-(s y : Λ)))

private lemma vstep (a : Fin d → Λ) {i} (hi : i < d) :
    Matrix.diagonal a * Matrix.vandermonde a * low Λ d i =
      Matrix.vandermonde a * raiseDeg Λ d 1 * low Λ d i := by
  ext x y
  rw [mul_low, mul_low]
  split
  next l =>
    rw [Matrix.diagonal_mul, mul_raise, dite_eq_left (by omega), Matrix.vandermonde_apply,
      Matrix.vandermonde_apply]
    exact (pow_succ' ..).symm
  rfl

include hs

omit [Fintype Y] [DecidableEq Y] in
private lemma vunit (j : Fin d → Y) (hj : Function.Injective j) :
    IsUnit (Matrix.vandermonde (fun i => (s (j i) : Λ))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde]
  have prod (S : Finset (Fin d)) (f : Fin d → Λ) (h : ∀ i ∈ S, IsUnit (f i)) :
      IsUnit (∏ i ∈ S, f i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      exact (h i (by simp)).mul (ih fun k hk => h k (by simp [hk]))
  refine prod _ _ fun i _ => prod _ _ fun k hk => hs _ _ (hj.ne ?_)
  exact (Finset.mem_Ioi.mp hk).ne'

omit [Fintype Y] [DecidableEq Y] [DecidableEq K] in
private lemma interp (ht : d * Fintype.card K = t) {n}
    (e : Y ≃ Fin d × (K × Fin n)) (g : Y → Λ) (u : Fin n) :
    ∃ c : Fin t → Λ, ∀ x : Y, (e x).2.2 = u →
      g x = ∑ j : Fin t, (s x : Λ)^j.val * c j := by
  let p : Fin t ≃ Fin d × K := Fintype.equivOfCardEq (by simp [ht])
  let j (i : Fin t) := e.symm ((p i).1, ((p i).2, u))
  have hj : Function.Injective j := by
    intro i k h
    simp [j] at h
    exact p.injective (Prod.ext h.1 h.2)
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (vunit hs j hj) (g ∘ j)
  refine ⟨c,fun x hx => ?_⟩
  let i := p.symm ((e x).1, (e x).2.1)
  have eq : j i = x := by
    apply e.injective
    simp [j, i, ← hx]
  rw [← eq]
  exact (congrFun hc i).symm

lemma basis_exists (ht : d * Fintype.card K = t) (hd : t ∣ Fintype.card Y) :
    Nonempty (PolyBasis K s d t) := by
  obtain ⟨n,hn⟩ := hd
  let e : Y ≃ Fin d × (K × Fin n) := Fintype.equivOfCardEq (by simp [hn, ← ht, mul_assoc])
  let a (k : K × Fin n) (i) := (s (e.symm (i,k)) : Λ)
  let v k := Matrix.vandermonde (a k)
  have unit (k) : IsUnit (v k) :=
    vunit hs _ (fun _ _ h => (Prod.mk.inj (e.symm.injective h)).1)
  have un : IsUnit v := by
    refine ⟨⟨v, fun k => ↑((unit k).unit⁻¹), ?_, ?_⟩, rfl⟩
    · exact funext fun k => (unit k).unit.mul_inv
    · exact funext fun k => (unit k).unit.inv_mul
  obtain ⟨V,hV⟩ := un.map (blocks e)
  refine ⟨⟨n,e,V,?_,?_,interp hs ht e⟩⟩
  · intro g hg
    rw [hV]
    exact blocks_commute _ _ hg
  intro i hi
  rw [← map_mul (changeBy V), changeBy_apply, changeBy_apply, hV]
  have sdiag : blocks e (fun k => Matrix.diagonal (a k)) =
      Matrix.diagonal (fun x => (s x : Λ)) := by rw [blocks_diagonal]; simp [a]
  rw [← mul_assoc, ← mul_assoc, ← sdiag]
  have am (M : Matrix (Fin d) (Fin d) Λ) : amp e M = blocks e (fun _ => M) := rfl
  rw [am, am, ← mul_assoc (blocks e v)]
  simp only [← map_mul]
  congr 2
  exact funext fun k => vstep (a k) hi

end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
end
end

/-!
# Matrices on Y × R for a polynomial basis
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid

section
variable {Λ Y : Type} [CommRing Λ] [Fintype Y] [DecidableEq Y]
  (R : Type) [Fintype R] [DecidableEq R]

def wide : Matrix Y Y Λ →+* Matrix (Y × R) (Y × R) Λ := amp (Equiv.refl _)

lemma wide_diag (f : Y → Λ) :
    wide R (Matrix.diagonal f) = Matrix.diagonal (fun x => f x.1) := amp_diagonal _ _
end

namespace PolyBasis

variable {Λ Y K : Type} [CommRing Λ] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K] {s : Y → Λˣ} {d t : ℕ}
  (B : PolyBasis K s d t)
  (R : Type) [Fintype R] [DecidableEq R]

def unit := unitMap (wide R) B.V

def degY : Matrix (Fin d) (Fin d) Λ →+* Matrix Y Y Λ :=
  (changeBy B.V).comp (amp B.chart)

def deg : Matrix (Fin d) (Fin d) Λ →+* Matrix (Y × R) (Y × R) Λ :=
  (wide R).comp B.degY

lemma deg_mul (M : Matrix (Fin d) (Fin d) Λ) :
    B.deg R M = changeBy (B.unit R) (wide R (amp B.chart M)) :=
  map_changeBy (wide R) B.V (amp B.chart M)

lemma deg_step (i : ℕ) (hi : i < d) :
    Matrix.diagonal (fun x => (s x.1 : Λ)) * B.deg R (low Λ d i) =
      B.deg R (raiseDeg Λ d 1) * B.deg R (low Λ d i) := by
  rw [← wide_diag R (fun x => (s x : Λ))]
  have e := congrArg (wide R) (B.step i hi)
  rw [map_mul, map_mul (wide R)] at e
  exact e

def mask (u : Fin B.n) (x : Y) : Λ := if (B.chart x).2.2 = u then 1 else 0

def pin (u : Fin B.n) : Matrix (Y × R) (Y × R) Λ :=
  Matrix.diagonal (fun x => B.mask u x.1)

lemma pin_wide (u : Fin B.n) : B.pin R u = wide R (Matrix.diagonal (B.mask u)) :=
  (wide_diag R _).symm

lemma pin_idem (u : Fin B.n) : B.pin R u * B.pin R u = B.pin R u := by
  unfold pin
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  unfold mask
  split <;> simp

lemma pin_comm_diagonal (u : Fin B.n) (g : Y × R → Λ) :
    Commute (Matrix.diagonal g) (B.pin R u) := by
  unfold Commute SemiconjBy pin
  simp [Matrix.diagonal_mul_diagonal, mul_comm]

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype R] in
lemma pin_sum : ∑ u, B.pin R u = 1 := by
  unfold pin
  rw [sum_diagonal]
  simp [mask]

lemma unit_comm (g : Y → Λ) (h : ∀ x y, (B.chart x).2 = (B.chart y).2 → g x = g y) :
    Commute (B.unit R : Matrix (Y × R) (Y × R) Λ) (Matrix.diagonal (fun x => g x.1)) := by
  rw [← wide_diag]
  exact (B.comm g h).map (wide R)

lemma pin_interp (g : Y → Λ) (u : Fin B.n) :
    ∃ c : Fin t → Λ, B.pin R u * Matrix.diagonal (fun x => g x.1) =
      B.pin R u * ∑ j : Fin t,
        Matrix.diagonal (fun x => (s x.1 : Λ)) ^ j.val * Matrix.diagonal (fun _ => c j) := by
  obtain ⟨c,hc⟩ := B.interp g u
  refine ⟨c, ?_⟩
  simp only [diagonal_pow, Matrix.diagonal_mul_diagonal, sum_diagonal, pin]
  congr 1
  funext x
  unfold mask
  split
  next h => rw [hc _ h]
  · simp

variable {R} {I : Type} [Fintype I] [DecidableEq I] (e : K × R ≃ I)

def layout : Y × R ≃ I × (Fin d × Fin B.n) where
  toFun x := (e ((B.chart x.1).2.1,x.2), (B.chart x.1).1, (B.chart x.1).2.2)
  invFun y := (B.chart.symm (y.2.1, (e.symm y.1).1, y.2.2), (e.symm y.1).2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

def outer : Matrix I I Λ →+* Matrix (Y × R) (Y × R) Λ :=
  (changeBy (B.unit R)).comp (amp (B.layout e))

lemma outer_pin (M : Matrix I I Λ) (u : Fin B.n) :
    Commute (B.outer e M) (B.pin R u) := by
  have h : Commute (amp (B.layout e) M) (B.pin R u) := by
    refine blocks_commute (B.layout e) (fun _ => M) (fun x y eq => ?_)
    have k : (B.chart x.1).2.2 = (B.chart y.1).2.2 := by exact (congrArg Prod.snd eq :)
    simp [mask, k]
  have k : changeBy (B.unit R) (B.pin R u) = B.pin R u :=
    changeBy_fixed _ _ (B.unit_comm R (B.mask u) (fun x y l => by simp [mask, l]))
  rw [← k]
  exact h.map (changeBy (B.unit R))

lemma outer_diag (g : K → Λ) :
    B.outer e (Matrix.diagonal (fun i => g (e.symm i).1)) =
      Matrix.diagonal (fun x => g (B.chart x.1).2.1) := by
  rw [outer, RingHom.comp_apply, amp_diagonal]
  simp only [layout, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  exact changeBy_fixed _ _ (B.unit_comm R (fun y => g (B.chart y).2.1)
    (fun _ _ h => by rw [h]))

set_option backward.isDefEq.respectTransparency.types false in
lemma outer_deg (M : Matrix I I Λ) (N : Matrix (Fin d) (Fin d) Λ) :
    Commute (B.outer e M) (B.deg R N) := by
  have swap : wide R (amp B.chart N) =
      amp ((B.layout e).trans (Equiv.prodComm ..)) (wide (Fin B.n) N) := by
    ext x y
    simp only [wide, amp_apply, Equiv.refl_apply, Equiv.trans_apply, Equiv.prodComm_apply,
      Prod.snd_swap, Prod.fst_swap, layout, Equiv.coe_fn_mk, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq]
    simp only [show ((B.chart x.1).2 = (B.chart y.1).2) =
      ((B.chart x.1).2.1 = (B.chart y.1).2.1 ∧ (B.chart x.1).2.2 = (B.chart y.1).2.2) from
      propext Prod.ext_iff]
    split_ifs <;> first | rfl | tauto
  rw [deg_mul, swap]
  exact (amp_commute _ _ _).map (changeBy (B.unit R))

end PolyBasis
end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
