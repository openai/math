module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Pairs of operators at two places

The archimedean and local operators compose and tensor componentwise. Bounded Laurent approximations determine admissibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter Matrix
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit
open scoped Matrix.Norms.L2Operator

variable {p : Plan}

@[ext]
structure PairedOperator (f : SelectedScales p) (X : Rack) where
  arch (i : f.I) : X.post p (f.n i) ⇝ X.post p (f.n i)
  loc (i : f.I) (b : ℕ) : GL (X (f.n i) b) ℂ

variable {f : SelectedScales p} {X Y : Rack}
namespace PairedOperator

instance : One (PairedOperator f X) := ⟨⟨fun _ => idG, fun _ _ => 1⟩⟩
instance : Mul (PairedOperator f X) := ⟨fun g h =>
  ⟨fun i => h.arch i ⨟ g.arch i, fun i b => g.loc i b * h.loc i b⟩⟩
instance : Inv (PairedOperator f X) := ⟨fun g => ⟨fun i => invG (g.arch i), fun i b => (g.loc i b)⁻¹⟩⟩

@[simp] lemma arch_one (i) : (1 : PairedOperator f X).arch i = idG := rfl
@[simp] lemma arch_mul (g h : PairedOperator f X) (i) : (g*h).arch i = h.arch i ⨟ g.arch i := rfl
@[simp] lemma arch_inv (g : PairedOperator f X) (i) : g⁻¹.arch i = invG (g.arch i) := rfl
@[simp] lemma loc_one (i b) : (1 : PairedOperator f X).loc i b = 1 := rfl
@[simp] lemma loc_mul (g h : PairedOperator f X) (i b) : (g*h).loc i b = g.loc i b * h.loc i b := rfl
@[simp] lemma loc_inv (g : PairedOperator f X) (i b) : g⁻¹.loc i b = (g.loc i b)⁻¹ := rfl

instance : Group (PairedOperator f X) where
  mul_one g := PairedOperator.ext (funext fun i => id_seq (g.arch i))
    (funext fun i => funext fun b => _root_.mul_one (g.loc i b))
  one_mul g := PairedOperator.ext (funext fun i => seq_id (g.arch i))
    (funext fun i => funext fun b => _root_.one_mul (g.loc i b))
  mul_assoc g h k := PairedOperator.ext
    (funext fun i => (Circuit.seq_assoc (k.arch i) (h.arch i) (g.arch i)).symm)
    (funext fun i => funext fun b => _root_.mul_assoc (g.loc i b) (h.loc i b) (k.loc i b))
  inv_mul_cancel g := PairedOperator.ext (funext fun i => self_seq_inv (g.arch i))
    (funext fun i => funext fun b => inv_mul_cancel (g.loc i b))

def par (g : PairedOperator f X) (h : PairedOperator f Y) : PairedOperator f (X.prod Y) where
  arch i := g.arch i ⨷ h.arch i
  loc i b := (g.loc i b).kronecker (h.loc i b)

@[simp] lemma arch_par (g : PairedOperator f X) (h : PairedOperator f Y) (i) :
    (g.par h).arch i = g.arch i ⨷ h.arch i := rfl

@[simp] lemma loc_par (g : PairedOperator f X) (h : PairedOperator f Y) (i b) :
    (g.par h).loc i b = (g.loc i b).kronecker (h.loc i b) := rfl

lemma par_one_one : (1 : PairedOperator f X).par (1 : PairedOperator f Y) = 1 :=
  PairedOperator.ext (funext fun i => par_id_id (A := X.post p (f.n i)) (B := Y.post p (f.n i)))
    (funext fun _ => funext fun _ => Units.ext one_kronecker_one)

lemma par_mul_par (g : PairedOperator f X) (h : PairedOperator f Y) (g' : PairedOperator f X) (h' : PairedOperator f Y) :
    g.par h * g'.par h' = (g*g').par (h*h') :=
  PairedOperator.ext (funext fun i => par_seq_par (g'.arch i) (h'.arch i) (g.arch i) (h.arch i))
    (funext fun _ => funext fun _ => Units.ext (mul_kronecker_mul ..).symm)

lemma inv_par (g : PairedOperator f X) (h : PairedOperator f Y) :
    (g.par h)⁻¹ = g⁻¹.par h⁻¹ :=
  PairedOperator.ext (funext fun i => invG_par (g.arch i) (h.arch i)) rfl

abbrev Routing (f : SelectedScales p) (X : Rack) :=
  ∀ i b, Equiv.Perm (X (f.n i) b)

def perm (f : SelectedScales p) (X : Rack) (e : Routing f X) : PairedOperator f X where
  arch i := MatrixIso.perm (e i)
  loc i b := ⟨(e i b).pmat ℂ, (e i b).symm.pmat ℂ,
    (e i b).pmat_mul_symm, (e i b).pmat_symm_mul⟩

@[simp] lemma arch_perm (e : Routing f X) (i) : (perm f X e).arch i = MatrixIso.perm (e i) := rfl

@[simp] lemma loc_perm_val (e : Routing f X) (i b) :
    ((perm f X e).loc i b).val = (e i b).pmat ℂ := rfl

lemma inv_perm (e : Routing f X) : (perm f X e)⁻¹ = perm f X (fun i b => (e i b).symm) := rfl

def EventuallyEqLocal (g h : PairedOperator f X) : Prop :=
  ∀ᶠ i in f.V, ∀ᶠ b in cloud, g.loc i b = h.loc i b

def Bounded (g : PairedOperator f X) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    ‖(g.arch i).mat b‖ ≤ Real.exp (C / p.t (f.n i) b) ∧
    ‖(g.arch i).back b‖ ≤ Real.exp (C / p.t (f.n i) b)

namespace Bounded

lemma one : Bounded (1 : PairedOperator f X) :=
  ⟨0, .of_forall fun _ => .of_forall fun _ => by
    rw [zero_div, Real.exp_zero]
    exact ⟨l2_opNorm_one_le, l2_opNorm_one_le⟩⟩

lemma perm (e : Routing f X) : Bounded (perm f X e) :=
  ⟨0, .of_forall fun _ => .of_forall fun _ => by
    rw [zero_div, Real.exp_zero]
    exact ⟨Equiv.norm_pmat_le _, Equiv.norm_pmat_le _⟩⟩

lemma inv {g : PairedOperator f X} (hg : g.Bounded) : g⁻¹.Bounded :=
  hg.imp fun _ h => h.mono fun _ hi => hi.mono fun _ hb => hb.symm

lemma mul {g h : PairedOperator f X} (hg : g.Bounded) (hh : h.Bounded) : (g*h).Bounded := by
  obtain ⟨C,hg⟩ := hg
  obtain ⟨D,hh⟩ := hh
  refine ⟨C+D, ?_⟩
  filter_upwards [hg,hh] with i hg hh
  filter_upwards [hg,hh] with b hg hh
  rw [add_div, Real.exp_add]
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul hg.1 hh.1 (norm_nonneg _) (Real.exp_pos _).le)
  · rw [mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul hh.2 hg.2 (norm_nonneg _) (Real.exp_pos _).le)

lemma par {g : PairedOperator f X} {h : PairedOperator f Y}
    (hg : g.Bounded) (hh : h.Bounded) : (g.par h).Bounded := by
  obtain ⟨C,hg⟩ := hg
  obtain ⟨D,hh⟩ := hh
  refine ⟨C+D, ?_⟩
  filter_upwards [hg,hh] with i hg hh
  filter_upwards [hg,hh] with b hg hh
  rw [add_div, Real.exp_add]
  exact ⟨(l2_opNorm_kronecker_le ..).trans
    (mul_le_mul hg.1 hh.1 (norm_nonneg _) (Real.exp_pos _).le),
    (l2_opNorm_kronecker_le ..).trans (mul_le_mul hg.2 hh.2 (norm_nonneg _) (Real.exp_pos _).le)⟩

end Bounded
end PairedOperator

/-- Allowed subgroup, compatible with parallel product. -/
structure Scope (f : SelectedScales p) where
  ok {X : Rack} : PairedOperator f X → Prop
  one {X : Rack} : ok (X := X) 1
  mul {X : Rack} {g h : PairedOperator f X} : ok g → ok h → ok (g*h)
  inv {X : Rack} {g : PairedOperator f X} : ok g → ok g⁻¹
  par {X Y : Rack} {g : PairedOperator f X} {h : PairedOperator f Y} : ok g → ok h → ok (g.par h)
  bounded {X : Rack} {g : PairedOperator f X} : ok g → g.Bounded

structure OperatorAdmissibility (f : SelectedScales p) where
  /-- Commands admitting common comparison. -/
  same : Scope f
  /-- Commands admitting arc comparison. -/
  arc : Scope f
  incl {X : Rack} {g : PairedOperator f X} : same.ok g → arc.ok g

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
