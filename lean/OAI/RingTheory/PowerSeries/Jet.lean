module

public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Finite jets of multivariate power series

The ring `Jet σ A n` retains the coefficients of total degree at most `n`.
Cutting from order `n + 1` to order `n` has square-zero kernel. A compatible
family of jets determines a unique formal series, and compatible homomorphisms
to the jet rings lift to a homomorphism to the formal series ring.
-/

public noncomputable section

namespace OAI.RingTheory.PowerSeries

open MvPowerSeries

variable (σ A : Type*) [CommRing A]

/-- Ideal cutting out the n-jet ring (quotient remembering degrees ≤ n). -/
@[expose] def jetIdeal (n : ℕ) : Ideal (MvPowerSeries σ A) where
  carrier := { f | ↑(n + 1 : ℕ) ≤ f.order }
  zero_mem' := by simp
  add_mem' hf hg := (le_min hf hg).trans min_order_le_add
  smul_mem' _ _ hf := hf.trans (le_add_self.trans le_order_mul)

/-- Series through degree n. -/
abbrev Jet (n : ℕ) := MvPowerSeries σ A ⧸ jetIdeal σ A n

variable {σ A} {n m : ℕ}

theorem mem_jetIdeal_iff {f : MvPowerSeries σ A} :
    f ∈ jetIdeal σ A n ↔ ↑(n + 1 : ℕ) ≤ f.order := Iff.rfl

/-- Quotient map. -/
@[expose] def jet (n : ℕ) : MvPowerSeries σ A →+* Jet σ A n := Ideal.Quotient.mk _

theorem jet_surjective (n : ℕ) :
    Function.Surjective (jet (σ := σ) (A := A) n) :=
  Ideal.Quotient.mk_surjective

theorem jet_eq_iff {f g : MvPowerSeries σ A} :
    jet n f = jet n g ↔ ∀ d, d.degree ≤ n → coeff d f = coeff d g := by
  rw [jet, Ideal.Quotient.eq, mem_jetIdeal_iff]
  constructor
  · intro h d hd
    have hd' : (d.degree : ℕ∞) < ↑(n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hd
    exact sub_eq_zero.mp (by rw [← map_sub]; exact coeff_of_lt_order (hd'.trans_le h))
  · intro h
    refine nat_le_order ?_
    intro d hd
    rw [map_sub, h d (Nat.le_of_lt_succ hd), sub_self]

theorem jet_eq_zero_iff {f : MvPowerSeries σ A} :
    jet n f = 0 ↔ f ∈ jetIdeal σ A n :=
  Ideal.Quotient.eq_zero_iff_mem

theorem jet_zero_eq_iff {f g : MvPowerSeries σ A} :
    jet 0 f = jet 0 g ↔ constantCoeff f = constantCoeff g := by
  simp [jet_eq_iff, Finsupp.degree_eq_zero_iff]

theorem jetIdeal_anti (h : m ≤ n) : jetIdeal σ A n ≤ jetIdeal σ A m := by
  intro f hf
  rw [mem_jetIdeal_iff] at *
  exact le_trans (by exact_mod_cast Nat.succ_le_succ h) hf

/-- Transition map between jet rings. -/
@[expose] def jetCut (h : m ≤ n) : Jet σ A n →+* Jet σ A m :=
  Ideal.Quotient.factor (jetIdeal_anti h)

theorem jetCut_jet (h : m ≤ n) (f : MvPowerSeries σ A) :
    jetCut h (jet n f) = jet m f :=
  Ideal.Quotient.factor_mk _ _

theorem jetCut_surjective (h : m ≤ n) :
    Function.Surjective (jetCut (σ := σ) (A := A) h) := by
  intro x
  obtain ⟨f, rfl⟩ := jet_surjective m x
  exact ⟨_, jetCut_jet h f⟩

theorem jetCut_self (x : Jet σ A n) : jetCut le_rfl x = x := by
  obtain ⟨f, rfl⟩ := jet_surjective n x
  exact jetCut_jet ..

theorem jetCut_trans {i : ℕ} (h : i ≤ m) (h' : m ≤ n) (x : Jet σ A n) :
    jetCut h (jetCut h' x) = jetCut (h.trans h') x := by
  obtain ⟨f, rfl⟩ := jet_surjective n x
  rw [jetCut_jet, jetCut_jet, jetCut_jet]

/-- Square-zero kernel between consecutive jet rings. -/
theorem jetCut_succ_mul {x y : Jet σ A (n + 1)}
    (hx : jetCut (Nat.le_succ n) x = 0) (hy : jetCut (Nat.le_succ n) y = 0) :
    x * y = 0 := by
  obtain ⟨f, rfl⟩ := jet_surjective _ x
  obtain ⟨g, rfl⟩ := jet_surjective _ y
  rw [jetCut_jet, jet_eq_zero_iff, mem_jetIdeal_iff] at hx hy
  rw [← map_mul, jet_eq_zero_iff, mem_jetIdeal_iff]
  refine le_trans ?_ ((add_le_add hx hy).trans le_order_mul)
  exact_mod_cast show n + 1 + 1 ≤ (n + 1) + (n + 1) by omega

theorem jetCut_succ_pow {p : ℕ} (hp : 2 ≤ p) (x : Jet σ A (n + 1))
    (hx : jetCut (Nat.le_succ n) x = 0) :
    x ^ p = 0 :=
  pow_eq_zero_of_le hp (by rw [pow_two]; exact jetCut_succ_mul hx hx)

theorem jet_ext {f g : MvPowerSeries σ A} (h : ∀ n, jet n f = jet n g) :
    f = g :=
  MvPowerSeries.ext fun d ↦ jet_eq_iff.mp (h d.degree) d le_rfl

/-- Completeness: compatible jets come from a series. -/
theorem exists_jet (x : ∀ n, Jet σ A n)
    (hx : ∀ n, jetCut (Nat.le_succ n) (x (n + 1)) = x n) :
    ∃ f, ∀ n, jet n f = x n := by
  have hx' (i j : ℕ) (h : i ≤ j) : jetCut h (x j) = x i := by
    induction j, h using Nat.le_induction with
    | base => exact jetCut_self _
    | succ j hij ih =>
      rw [← jetCut_trans hij (Nat.le_succ j), hx, ih]
  choose g hg using fun n ↦ jet_surjective n (x n)
  let f : MvPowerSeries σ A := fun d ↦ coeff d (g d.degree)
  refine ⟨f, ?_⟩
  intro n
  rw [← hg n, jet_eq_iff]
  intro d hd
  have e := (hx' _ _ hd).symm
  rw [← hg d.degree, ← hg n, jetCut_jet] at e
  exact jet_eq_iff.mp e d le_rfl

/-- A compatible family of ring maps into jet rings
assembles to one into formal series. -/
theorem exists_jet_ringHom {R : Type*} [CommRing R] (x : ∀ n, R →+* Jet σ A n)
    (hx : ∀ n, (jetCut (Nat.le_succ n)).comp (x (n + 1)) = x n) :
    ∃ f : R →+* MvPowerSeries σ A, ∀ n a, jet n (f a) = x n a := by
  choose f hf using fun a ↦ exists_jet (fun n ↦ x n a)
    (fun n ↦ DFunLike.congr_fun (hx n) a)
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_,
            map_one' := ?_, map_mul' := ?_ }, fun n a ↦ hf a n⟩
  all_goals first | apply jet_ext | intro a b; apply jet_ext
  all_goals intro n; simp [hf]

end OAI.RingTheory.PowerSeries
