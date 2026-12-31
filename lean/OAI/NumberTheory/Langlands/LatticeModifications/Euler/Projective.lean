module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Numeric
public import OAI.NumberTheory.Langlands.AG.PBPushAPI.PBAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.PushComp
import OAI.NumberTheory.Langlands.AG.PushScheme

/-!
# Integrating through projective bundles

Up to exponent n−1 the hyperplane finite difference pushes forward as
the unit (here using Euler, so no filtration/dimension hypothesis).
-/

public section
open CategoryTheory CategoryTheory.Limits
namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler
open AG Space QC

variable {k : Type} [Field k] {X Y : Space k} {d r : ℕ}

lemma ProperDim.comp (h : ProperDim X d) {f : Y ⟶ X}
    (hf : Proper f) (hd : FibersPureDim f r) : ProperDim Y (d+r) := by
  have g := h.proper.finiteType.locallyFiniteType.locallyFiniteExpansion
  have p := hf.finiteType.locallyFiniteType.locallyFiniteExpansion
  have := h.proper.ftSep
  have := hf.ftSep
  refine ⟨hf.comp h.proper, dim_le_iff.mpr fun y => ?_⟩
  obtain ⟨z,hz⟩ := fiber.exists_pt f _ y rfl
  rw [← hz, p.dimCl_formula (p.comp g) g, WithBot.coe_add, Nat.cast_add]
  have : IsScheme (fiber f (ptMap f y)) := p.representable (pb.isPullback ..)
  have := pt_quasiSober (fiber f (ptMap f y))
  exact add_le_add ((dimCl_le_dim _).trans h.dim_le)
    ((dimCl_le_dim _).trans (hd.fiber _).dim_le)

lemma ProperDim.iso (h : ProperDim X d) (f : Y ⟶ X) [IsIso f] : ProperDim Y d :=
  h.comp (Proper.of_isIso f) (OpenImm.of_isIso f).etale.fibersPureDim


lemma deg_e (L : Line X) : deg X (e L.cls) = L.sheaf.chi := by
  rw [deg, integrate_e, chi_iso (tensorLid _)]

lemma e_pow (x : Pic X) (n : ℕ) : e x ^ n = e (n • x) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, e_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, e_add]

section
variable [HigherAPI]

private lemma deg_bc_of_unit [QcSepScheme X] [QcSepScheme Y] (f : Y ⟶ X)
    (acyc : ∀ M : QC X, ((pull f).obj M).AcyclicOver f)
    (iso : ∀ M : QC X, IsIso ((pullPushAdj f).unit.app M))
    (a : R X) : deg Y (bc f a) = deg X a := by
  induction a using induction with
  | line L =>
    have := iso L.sheaf
    let e' := asIso ((pullPushAdj f).unit.app L.sheaf)
    rw [bc_e, Pic.pull_cls, deg_e, deg_e,
        chi_iso (M := L.sheaf) e']
    exact congrArg _ (chi_push (acyc _)).symm
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul t a ha => rw [map_smul, map_smul, map_smul, ha]

lemma deg_iso (hp : Proper (toPt X)) (f : Y ⟶ X) [IsIso f] (a : R X) :
    deg Y (bc f a) = deg X a := by
  have := hp.ftSep
  have := (Proper.of_isIso f).ftSep
  have := pull_equivalence f
  exact deg_bc_of_unit f (fun _ => HigherAPI.acyclicOver_affine (Affine.of_isIso f) _)
    (fun _ => inferInstance) a

end


variable [Grass.API] {E : QC X} (he : E.HasRank r)
include he

lemma prop_proj : Proper (Grass.π E 1) :=
  Grass.proper_π he.isBundle.isFinite 1

lemma ProperDim.proj (h : ProperDim X d) :
    ProperDim (ProjB E) (d+(r-1)) :=
  h.comp (prop_proj he) (by simpa using Grass.fibersPureDim_π he 1)

variable [HigherAPI] [PBPushAPI] (hp : Proper (toPt X))
include hp

lemma deg_bc (hr : 0 < r) (a : R X) :
    deg _ (bc (Grass.π E 1) a) = deg X a := by
  have := hp.ftSep
  have := (prop_proj he).ftSep
  exact deg_bc_of_unit _ (PBPushAPI.pull_acyclic he hr) (PBPushAPI.unit he hr) a

lemma deg_neg (a : R X) {m : ℕ} (hm : 0 < m) (hr : m < r) :
    deg _ (bc (Grass.π E 1) a * e (-(ProjB.O1 E).cls) ^ m) = 0 := by
  have := hp.ftSep
  have := (prop_proj he).ftSep
  have hd : -(r : ℤ) < -(m : ℤ) := by omega
  induction a using induction with
  | line L =>
    have hc : m • -(ProjB.O1 E).cls = ((ProjB.O1 E).pow (-m)).cls := by simp
    rw [bc_e, Pic.pull_cls, e_pow, hc, ← e_add, ← Line.cls_mul, deg_e]
    change (QC.chi (((pull _).obj L.sheaf).twist (ProjB.O1 E) (-m)) : ℝ) = 0
    rw [← chi_push (PBPushAPI.acyclic he hd _),
        chi_zero (PBPushAPI.zero he hd (by omega) _), Int.cast_zero]
  | add _ _ ha hb => rw [map_add, add_mul, map_add, ha, hb, add_zero]
  | smul _ _ ha => rw [map_smul, smul_mul_assoc, map_smul, ha, smul_zero]

lemma deg_hyper (a : R X) {m : ℕ} (hm : m < r) :
    deg _ (bc (Grass.π E 1) a * c (ProjB.O1 E).cls ^ m) = deg X a := by
  suffices ∀ i, m+i < r →
      deg _ (bc (Grass.π E 1) a * (c (ProjB.O1 E).cls ^ m * e (-(ProjB.O1 E).cls) ^ i)) =
        if i = 0 then deg X a else 0 by
    simpa using this 0 hm
  clear hm
  induction m with
  | zero =>
    intro i hi
    rw [pow_zero, one_mul]
    split
    · subst i
      rw [pow_zero, mul_one, deg_bc he hp (by omega)]
    · exact deg_neg he hp a (by omega) (by omega)
  | succ m ih =>
    intro i hi
    have e' : c (ProjB.O1 E).cls ^ (m+1) =
      c (ProjB.O1 E).cls ^ m * (1 - e (-(ProjB.O1 E).cls)) := pow_succ ..
    rw [e', mul_assoc (c _ ^ m), sub_mul, one_mul, ← pow_succ',
      mul_sub, mul_sub, map_sub, ih i (by omega), ih (i+1) (by omega),
      ite_eq_right (Nat.succ_ne_zero _), sub_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Euler

