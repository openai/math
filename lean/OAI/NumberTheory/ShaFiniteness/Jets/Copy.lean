module
public import OAI.NumberTheory.ShaFiniteness.Green.World
public import OAI.NumberTheory.ShaFiniteness.Jets.Rank

/-!
## Field of definition API for matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Classical

variable {K : Amb} {ι κ : Type*}

def castDown (K : Amb) (z : ℂ) : K := if h : z ∈ K then ⟨z,h⟩ else 0

@[simp] lemma coe_castDown {z : ℂ} (h : z ∈ K) : (castDown K z : ℂ) = z := by
  simp [castDown,h]

def Copy (A : Matrix ι ι K) (B : Matrix ι ι ℂ) := ∀ x y, (A x y : ℂ) = B x y

def copy (K : Amb) (B : Matrix ι ι ℂ) : Matrix ι ι K := B.map (castDown K)

lemma copy_of_mem {B : Matrix ι ι ℂ} (h : ∀ x y, B x y ∈ K) :
    Copy (copy K B) B := fun x y => coe_castDown (h x y)

namespace Copy

variable {A A' : Matrix ι ι K} {B B' : Matrix ι ι ℂ}

lemma unique (h : Copy A B) (h' : Copy A' B) : A = A' :=
  Matrix.ext fun i j => Subtype.ext ((h i j).trans (h' i j).symm)

lemma sub (h : Copy A B) (h' : Copy A' B') : Copy (A-A') (B-B') :=
  fun i j => by simp [h i j, h' i j]

lemma scalar (h : Copy A B) {a : K} {b : ℂ} (he : (a:ℂ) = b) :
    Copy (a • A) (b • B) :=
  fun i j => by simp [he, h i j]

lemma one [DecidableEq ι] : Copy (1 : Matrix ι ι K) 1 := by
  intro x y; by_cases h : x=y <;> simp [Matrix.one_apply,h]

lemma restrict (h : Copy A B) (f : κ → ι) :
    Copy (A.submatrix f f) (B.submatrix f f) := fun _ _ => h _ _

lemma map_eq (h : Copy A B) : A.map K.val.toRingHom = B := Matrix.ext h

variable [Fintype ι]

lemma mul (h : Copy A B) (h' : Copy A' B') : Copy (A*A') (B*B') := by
  rw [← h.map_eq, ← h'.map_eq, ← Matrix.map_mul]
  intro _ _; rfl

lemma rank (h : Copy A B) : A.rank = B.rank := by rw [← h.map_eq, rank_map]

lemma unit [DecidableEq ι] (h : Copy A B) (hb : IsUnit B) : IsUnit A := by
  rw [← h.map_eq] at hb
  change IsUnit (K.val.toRingHom.mapMatrix A) at hb
  rwa [Matrix.isUnit_iff_isUnit_det, ← K.val.toRingHom.map_det, isUnit_iff_ne_zero,
    map_ne_zero_iff _ K.val.toRingHom.injective, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det] at hb

end Copy


variable [NumberField K]

lemma extendInfinite (v : Arch K) :
    ∃ e : AutC, ∀ x : K, e x = v x := by
  obtain ⟨(_|_),h⟩ := place_surjective K (.arch v)
  · rw [place] at h
    exact ⟨_, RingHom.congr_fun (Place.arch.inj h)⟩
  · cases h

lemma extendFinite {p : Nat.Primes} (v : FinEmb K p) :
    ∃ e : ℂ ≃+* Cp p, ∀ x : K, e x = v x := by
  obtain ⟨(_|_),h⟩ := place_surjective K (.fin ⟨p,v⟩)
  · cases h
  · simp only [place, Place.fin.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    exact ⟨_, RingHom.congr_fun (eq_of_heq h)⟩

lemma integral_fin {x : K}
    (h : ∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p), ‖e x‖ ≤ 1) : IsIntegral ℤ x :=
  integral_of_fin fun p v => by obtain ⟨e,he⟩ := extendFinite v; rw [← he]; exact h p e

end OAI.NumberTheory.ShaFiniteness.Jets
