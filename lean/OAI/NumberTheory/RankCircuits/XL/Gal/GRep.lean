module

public import OAI.NumberTheory.RankCircuits.XL.North.Pole
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North
open scoped Matrix

/-- Two by two matrices. -/
abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A

variable {p q : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]

/-- A mod-p representation with determinant the reduction of χ. -/
structure Resid (χ : G →* ℤ_[p]ˣ) where
  rho : G →* Mat (ZMod p)
  continuous : Continuous rho
  det (g : G) : (rho g).det = PadicInt.toZMod (χ g : ℤ_[p])

/-- Integral p-adic representation with cyclotomic determinant. -/
structure GRep (p : Nat.Primes) where
  rho : GQ →* Mat ℤ_[p]
  continuous : Continuous rho
  det (g : GQ) : (rho g).det = (cycl p g : ℤ_[p])

def locCyc (p q : Nat.Primes) : GLoc q →* ℤ_[p]ˣ :=
  (cycl p).comp (loc q)

abbrev GRes (p : Nat.Primes) := Resid (cycl p)
abbrev LRes (p q : Nat.Primes) := Resid (locCyc p q)

variable {χ : G →* ℤ_[p]ˣ}

theorem Resid.ext {r s : Resid χ} (h : ∀ g, r.rho g = s.rho g) : r = s := by
  have he := DFunLike.ext _ _ h
  cases r; cases s; cases he; rfl

theorem GRep.ext {V W : GRep p} (h : ∀ g, V.rho g = W.rho g) : V = W := by
  have he := DFunLike.ext _ _ h
  cases V; cases W; cases he; rfl

theorem map_mat_trace {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (m : Mat A) :
    f m.trace = (f.mapMatrix m).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
  rfl

namespace Resid

variable (r : Resid χ)

def tr (g : G) : ZMod p := (r.rho g).trace

lemma continuous_tr : Continuous r.tr := r.continuous.matrix_trace

lemma tr_mul_comm (g h : G) : r.tr (g * h) = r.tr (h * g) := by
  rw [tr, tr, map_mul, map_mul, Matrix.trace_mul_comm]

lemma tr_conj (g h : G) : r.tr (g * h * g⁻¹) = r.tr h := by
  rw [tr_mul_comm, inv_mul_cancel_left]

/-- The full-matrix span condition for absolute irreducibility. -/
def Irred : Prop := Submodule.span (ZMod p) (Set.range r.rho) = ⊤

end Resid

namespace LRes

variable (r : LRes p q)

def Ur : Prop := ∀ g ∈ inertia q, r.rho g = 1

def Tame : Prop := ∀ g ∈ wild q, r.rho g = 1

def ScalarI : Prop := ∀ g ∈ inertia q, ∃ a : ZMod p, r.rho g = a • 1

def ScalarW : Prop := ∀ g ∈ wild q, ∃ a : ZMod p, r.rho g = a • 1

def Mild : Prop := r.ScalarW → r.Tame ∧ r.tr (tau q) ≠ -2

end LRes

namespace GRes

variable (r : GRes p)

def here (q : Nat.Primes) : LRes p q where
  rho := r.rho.comp (loc q)
  continuous := r.continuous.comp (continuous_loc q)
  det _ := r.det _

lemma det_rho (g : GQ) : (r.rho g).det = (cycl₁ p g : ZMod p) :=
  (r.det g).trans (cycl₁_val p g).symm

lemma here_rho (g : GLoc q) : (r.here q).rho g = r.rho (loc q g) := rfl
lemma here_tr (g : GLoc q) : (r.here q).tr g = r.tr (loc q g) := rfl

def trFr (q : Nat.Primes) : ZMod p := r.tr (loc q (frob q))

/-- Full span on the kernel of the mod-p cyclotomic character. -/
def Adequate : Prop :=
  Submodule.span (ZMod p) (r.rho '' {g | cycl₁ p g = 1}) = ⊤

theorem Adequate.irred {r : GRes p} (h : r.Adequate) : r.Irred := by
  exact top_unique (h.ge.trans (Submodule.span_mono (Set.image_subset_range _ _)))

abbrev Ur (q : Nat.Primes) : Prop := (r.here q).Ur
abbrev Tame (q : Nat.Primes) : Prop := (r.here q).Tame
abbrev ScalarI (q : Nat.Primes) : Prop := (r.here q).ScalarI
abbrev ScalarW (q : Nat.Primes) : Prop := (r.here q).ScalarW
def Mild : Prop := ∀ q ≠ p, (r.here q).Mild

end GRes

namespace GRep

variable (V : GRep p)

def tr (g : GQ) : ℤ_[p] := (V.rho g).trace

def trFr (q : Nat.Primes) : ℤ_[p] := V.tr (loc q (frob q))

lemma continuous_tr : Continuous V.tr := V.continuous.matrix_trace

lemma tr_mul_comm (g h : GQ) : V.tr (g * h) = V.tr (h * g) := by
  rw [tr, tr, map_mul, map_mul, Matrix.trace_mul_comm]

lemma tr_conj (g h : GQ) : V.tr (g * h * g⁻¹) = V.tr h := by
  rw [tr_mul_comm, inv_mul_cancel_left]

def bar : GRes p where
  rho := PadicInt.toZMod.mapMatrix.toMonoidHom.comp V.rho
  continuous := V.continuous.matrix_map continuous_toZMod
  det g := by rw [← V.det, RingHom.map_det]; rfl

lemma bar_rho (g : GQ) : V.bar.rho g = PadicInt.toZMod.mapMatrix (V.rho g) := rfl

lemma bar_rho_apply (g : GQ) (i j : Fin 2) :
    V.bar.rho g i j = PadicInt.toZMod (V.rho g i j) := rfl

lemma bar_tr (g : GQ) : V.bar.tr g = PadicInt.toZMod (V.tr g) :=
  (map_mat_trace _ _).symm

lemma bar_trFr (q : Nat.Primes) : V.bar.trFr q = PadicInt.toZMod (V.trFr q) := V.bar_tr _

abbrev Irred : Prop := V.bar.Irred
abbrev Adequate : Prop := V.bar.Adequate
abbrev Mild : Prop := V.bar.Mild

def Ur (q : Nat.Primes) : Prop := ∀ g ∈ inertia q, V.rho (loc q g) = 1

def Tame (q : Nat.Primes) : Prop := ∀ g ∈ wild q, V.rho (loc q g) = 1

def FiniteAt (q : Nat.Primes) : Prop :=
  (Set.range fun g : inertia q => V.rho (loc q g)).Finite

def HasInv (q : Nat.Primes) : Prop :=
  ∃ v : Fin 2 → ℤ_[p], v ≠ 0 ∧ ∀ g ∈ inertia q, V.rho (loc q g) *ᵥ v = v

variable {V}

lemma Ur.bar (h : V.Ur q) : V.bar.Ur q := by
  intro g hg
  rw [GRes.here_rho, bar_rho, h g hg, map_one]

lemma Tame.bar (h : V.Tame q) : V.bar.Tame q := by
  intro g hg
  rw [GRes.here_rho, bar_rho, h g hg, map_one]

lemma Ur.tame (h : V.Ur q) : V.Tame q :=
  fun g hg => h g (wild_le_inertia q hg)

lemma Ur.finiteAt (h : V.Ur q) : V.FiniteAt q :=
  (Set.finite_singleton 1).subset (Set.range_subset_iff.mpr fun g =>
    Set.mem_singleton_iff.mpr (h _ g.property))

lemma Ur.hasInv (h : V.Ur q) : V.HasInv q := by
  refine ⟨1, one_ne_zero, fun g hg => ?_⟩
  rw [h g hg, Matrix.one_mulVec]

end GRep

end OAI.NumberTheory.RankCircuits.XL.Gal
