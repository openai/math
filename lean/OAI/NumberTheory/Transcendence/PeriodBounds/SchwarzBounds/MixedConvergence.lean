module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Continuity
public import OAI.NumberTheory.PadicHodge.HodgeNumber
import OAI.NumberTheory.Transcendence.IteratedPeriods.OpposedFiltrationDegree

/-!
# Convergence and counting conventions for mixed Hodge structures

From Motion/Counts (split/imports for statement independence).
Credits especially Groups.Hodge, OAI.NumberTheory.Transcendence.IteratedPeriods.Beam,
OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.Opposition and OAI.NumberTheory.PadicHodge.Color.HodgeNumber;
cf. also OAI.NumberTheory.Transcendence.IteratedPeriods.G.Native on number rigidity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Groups OAI.NumberTheory.Transcendence.IteratedPeriods Matrix Filter Topology Module

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {I : Type*}

structure HodgeConvergence (l : Filter I) (X : I → MHS n) (M : MHS n) : Prop where
  wt : ∀ᶠ i in l, (X i).W = M.W
  beam (p : ℤ) : OAI.NumberTheory.Transcendence.Groups.Subspace.Approaches l (M.F p) (fun i => (X i).F p)

namespace Counts

variable (M : MHS n)

/-- Weight graded piece. Over ℂ. -/
def gr (w : ℤ) := (M.W w).map (M.W (w - 1)).mkQ

def grF (w p : ℤ) := (M.W w ⊓ M.F p).map (M.W (w - 1)).mkQ

def double (w p : ℤ) := (grF M w p).map (grF M w (p+1)).mkQ

def graded (p q : ℤ) : ℕ := finrank ℂ (double M (p+q) p)

open OAI.NumberTheory.PadicHodge

private lemma hdim_q {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : Submodule ℂ V) :
    hdim (B.map A.mkQ) = hdim B - hdim (B ⊓ A) := by
  have e := A.mkQ.finrank_map_add_finrank_inf_ker B
  rw [Submodule.ker_mkQ] at e
  unfold hdim
  omega

lemma gr_dim (w : ℤ) :
    hdim (gr M w) = hdim (M.W w) - hdim (M.W (w-1)) := by
  rw [gr, hdim_q, inf_of_le_right (M.opposed.monoW (by omega))]

lemma grF_dim (w p : ℤ) :
    hdim (grF M w p) = hdim (M.W w ⊓ M.F p) - hdim (M.W (w-1) ⊓ M.F p) := by
  rw [grF, hdim_q, inf_right_comm, inf_of_le_right (M.opposed.monoW (by omega))]

lemma double_dim (w p : ℤ) :
    hdim (double M w p) = hdim (grF M w p) - hdim (grF M w (p+1)) := by
  rw [double, hdim_q, inf_of_le_right]
  exact Submodule.map_mono (inf_le_inf le_rfl (M.opposed.antiF (by omega)))

open OAI.NumberTheory.Transcendence.IteratedPeriods in
lemma gr_finite : Function.HasFiniteSupport (fun w => hdim (gr M w)) := by
  -- As in sumFormula, use OAI.Algebra.DiscreteMoment profile on the entire space
  simpa only [gr_dim, top_inf_eq] using!
    ((Monodromy.weaklyOpposed M.opposed).w.profile ⊤).hasFiniteSupport_difference

structure Equal (M N : MHS n) : Prop where
  flat : N.W = M.W
  f (p) : hdim (N.F p) = hdim (M.F p)
  joint (w p) : hdim (N.W w ⊓ N.F p) = hdim (M.W w ⊓ M.F p)
  hodge (p q) : graded N p q = graded M p q

lemma hdim_inter {M : MHS n} {N : MHS m} {f : Matrix m n ℂ}
    (hm : Function.Injective f.mulVec) (h : M.IsHom N f) (p) :
    hdim (f.mulVecLin.range ⊓ N.F p) = hdim (M.F p) := by
  rw [← h.strictF]
  exact congrArg _ (Submodule.equivMapOfInjective f.mulVecLin hm _).finrank_eq.symm

end Counts

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
