module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PairTest
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.UCusp.Operations

/-!
# Recovering the isobar from cofinite Euler factors
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open Extensions

open _root_.Filter GlobalLanglandsGroup PairTest

class Uniqueness : Prop where
  unique {F : Type} [Field F] [NumberField F] (A B : Isobar F)
    (h : ∀ᶠ v in cofinite, A.satake v = B.satake v) : A = B

variable {F : Type} [Field F] [NumberField F]

open EulerData in
private theorem incomplete {D E : EulerData F} {ε ε' : ℂˣ} {m m' : ℝ → ℕ}
    (h : Profile D ε m) (g : Profile E ε' m')
    (eq : ∀ᶠ v in cofinite, D.roots v = E.roots v) :
    m 0 = m' 0 := by
  let S := (eventually_cofinite.mp eq).toFinset
  have l : (D.omit S).L = (E.omit S).L := by
    apply (h.cont.omit S).L_eq_of_roots
    funext v
    rw [roots_omit, roots_omit]
    split <;> simp_all [S]
  have left := h.order 1 (by simp)
  have right := g.order 1 (by simp)
  have hp : 0 < (1 : ℂ).re := by simp
  rw [ord_completedCentered, h.tempered.ord_completed hp,
    ← h.cont.ord_L_omit S h.tempered.growth hp, l] at left
  rw [ord_completedCentered, g.tempered.ord_completed hp,
    ← g.cont.ord_L_omit S g.tempered.growth hp] at right
  simpa using left.symm.trans right


private theorem tensor (rs : RS.ProductTheorem F) (A : Isobar F)
    {n : ℕ} [NeZero n] (τ : UCusp F n) (v)
    (h : A.Unramified v) (t : (Isobar.of τ).Unramified v) :
    (A.pair (.of τ)).roots v = (A.satake v).tensor (τ.satake v) := by
  induction A using Multiset.induction with
  | empty => simp [Isobar.pair]
  | cons p A ih =>
    rw [Isobar.unramified_cons] at h
    rw [PairTest.cons, Isobar.satake_cons, EulerData.roots_mul, ih h.2,
      Multiset.add_tensor]
    congr 1
    exact (rs.product p.cusp τ).pair.roots v h.1 ((Isobar.unramified_of ..).mp t)

variable [IsobarSatake]

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K] {e : ClosureHom ℚ F}

theorem recover (rs : RS.ProductTheorem F) (hz : Ze K e) (A B : Isobar F)
    (h : ∀ᶠ v in cofinite, A.satake v = B.satake v) : A = B := by
  refine Isobar.mult_ext A B fun p => ?_
  suffices hf : ∀ᶠ v in cofinite,
      (A.pair (.of p.cusp.dual)).roots v = (B.pair (.of p.cusp.dual)).roots v by
    simpa [UCusp.shift_zero] using
      incomplete (paired rs hz A p.cusp) (paired rs hz B p.cusp) hf
  filter_upwards [IsobarSatake.unramified A, IsobarSatake.unramified B,
    IsobarSatake.unramified (.of p.cusp.dual), h] with v a b t s
  rw [tensor rs _ _ _ a t, tensor rs _ _ _ b t, s]

end

variable [Uniqueness]

theorem Uniqueness.of_finite {A B : Isobar F}
    (h : ∀ v, A.params.finite v = B.params.finite v) :
    A = B := by
  apply Uniqueness.unique
  filter_upwards [IsobarSatake.unramified A, IsobarSatake.unramified B] with v a b
  rw [IsobarSatake.satake _ _ a, IsobarSatake.satake _ _ b, h]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [HasCoeff K] [Corr K] [ParamCorr K]
  {e : ClosureHom ℚ F}

theorem Uniqueness.unitary {P Q : Param (ZF K e)} (p : P.Unitary) (q : Q.Unitary)
    (h : ∀ᶠ v in cofinite, P.gFrobRoots v = Q.gFrobRoots v) :
    P = Q := by
  obtain ⟨A, rfl⟩ := Isobar.exists_globalParam p
  obtain ⟨B, rfl⟩ := Isobar.exists_globalParam q
  apply congrArg
  apply Uniqueness.unique
  filter_upwards [h, isobar_satake_global K e A, isobar_satake_global K e B]
    with v s a b using a.trans (s.trans b.symm)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
