module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Binary
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Graphs
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InitialFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FilteredConnections
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Ratios
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.GraphClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Shifts, and graph lemma from log flags

*Arithmetic estimates* 8.9. We use the cohomology orientation (Tate −1 and unit;
no duals needed). The geometry input `LogFlags` is generation
for the flags of logarithmic slope at a torsion center.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Groups Matrix
open scoped PowerSeries LaurentSeries

open MatrixApprox

namespace FormalFlags

lemma ModuleFlag.jump_tensor {R n : Type} [CommRing R] [Fintype n]
    {F : ModuleFlag R n} (anti : Antitone F) (d : ℤ) :
    ((jump d).tensor F).map (basisMap R (Equiv.punitProd n)) = F.shift d := by
  refine le_antisymm (map_le_iff.mpr fun k => tensor_le ?_) (fun k y hy => ?_)
  · intro i j e x hx y hy
    by_cases h : d < i
    · rw [mem_jump.mp hx h]
      simp
    rw [mem_comap, basisMap_mulVec_equiv]
    exact (F (k-d)).smul_mem (x ()) (anti (show k - d ≤ j by omega) hy)
  · refine mem_map.mpr ⟨vecTensor (fun _ => 1) y, tensor_memH (add_sub_cancel ..)
      (by simp [jump]) hy, ?_⟩
    rw [basisMap_mulVec_equiv]
    exact funext fun _ => one_mul _

variable {K : IntermediateField ℚ ℂ}

def pennant (D : Desk K) (i : ℤ) : Slot 2 K Unit :=
  ⟨D,_,.tate i⟩

def chest (D : Desk K) : Slot 2 K PairIx :=
  ⟨D,_,.sum (.tate (-1)) (.tate 0)⟩

lemma pennant_unit (D : Desk K) : (pennant D 0).IsUnit := rfl

lemma pennant_on (D : Desk K) (i : ℤ) {E : Desk K}
    (h : (pennant D i).D ≤ E) :
    (pennant D i).on h = Panel.tate 2 E i := by
  change (Panel.powers 2 D Unit i).pull (Desk.arrow (show D ≤ E from h)) = _
  exact Panel.pull_powers _

lemma chest_sum (D : Desk K) :
    (pennant D (-1)).IsSum (pennant D 0) (chest D) := by
  refine ⟨le_rfl,le_rfl,?_⟩
  exact congrArg₂ (fun X Y : Panel 2 D Unit => X.sum Y)
    (pennant_on D (-1) (E := D) le_rfl).symm (pennant_on D 0 (E := D) le_rfl).symm

def LogFlags (l : Bool) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (D : Desk K) (ζ : K) (r : ℚ), ζ ≠ 1 ∧
    Complex.exp (r * (2 * Real.pi * Complex.I)) = (ζ:ℂ) ∧
    ∀ f, IsLogPeriod ζ r f → (chest D).GenL l (ModuleFlag.graph f)

lemma pennant_flag [AlgebraicFlagLaws] [HodgeEstimate] (D : Desk K) (i : ℤ) :
    (pennant D i).flag = ModuleFlag.jump (-i) := by
  funext p
  have e := (AlgebraicFlagLaws.gleam (pennant D i).ok.sound).rank D.val D.zero p
  change Module.finrank K ((pennant D i).flag p) =
    Module.finrank ℂ ((MHS.step Unit (-i)).F p) at e
  rw [MHS.step_F, stepF] at e
  by_cases h : p ≤ -i
  · rw [ModuleFlag.jump, ite_eq_left h]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [e, ite_eq_left h]
    simp
  rw [ModuleFlag.jump, ite_eq_right h]
  rw [← Submodule.finrank_eq_zero, e, ite_eq_right h]
  simp

variable {l : Bool} [FlagMinimality] [IsAlgClosed K]

lemma pennant_gen [AlgebraicFlagLaws] [HodgeEstimate] [HodgeGenerationLaws] (D : Desk K) (i : ℤ) :
    (pennant D i).GenL l (ModuleFlag.jump (-i)) := by
  have h := ((HodgeGenerationLaws.hodgeFlagGeneration K l).hodge (pennant D i)).genL
  rw [pennant_flag] at h
  have e : (ModuleFlag.jump (-i) : ModuleFlag K Unit).vecScale (algebraMap K K⸨X⸩) = ModuleFlag.jump (-i) := by
    funext p
    rw [ModuleFlag.vecScale, ModuleFlag.jump, ModuleFlag.jump]
    split <;> simp
  rwa [e] at h

variable [Laws]
variable {n : Type} [DecidableEq n] [Fintype n]

private lemma step_shift {U : Slot 2 K Unit} {X Y : Slot 2 K n} {d F}
    (j : U.GenL l (ModuleFlag.jump d)) (h : X.GenL l F)
    {P} (t : U.IsTensor X P) (m : P.Map Y (basisMap K (Equiv.punitProd n))) :
    Y.GenL l (F.shift d) := by
  have w := (j.tensor h t).map m (mbij_basisMap _).2
  rwa [castL, basisMap_map, ModuleFlag.jump_tensor h.good.anti] at w

variable [MarkedBaseChange] [Calendar]

lemma unit_shift (D : Desk K) {X : Slot 2 K n} {d F}
    (j : (pennant D 0).GenL l (ModuleFlag.jump d)) (h : X.GenL l F) :
    X.GenL l (F.shift d) := by
  obtain ⟨_,t⟩ := (pennant D 0).exists_tensor X
  exact step_shift j h t ((pennant_unit D).left t).1

variable [AlgebraicFlagLaws] [HodgeEstimate] [HodgeGenerationLaws]

private lemma negative (D : Desk K) (j : (pennant D (-1)).GenL l (ModuleFlag.jump 0)) :
    (pennant D 0).GenL l (ModuleFlag.jump (-1)) := by
  obtain ⟨P,t⟩ := (pennant D 1).exists_tensor (pennant D (-1))
  have k := step_shift (Y := pennant D 0) (pennant_gen D 1) j t
  rw [ModuleFlag.shift_jump, zero_add] at k
  refine k (Slot.perm le_rfl (show (pennant D 0).D ≤ P.D from t.left_le) ?_).1
  rw [t.on t.left_le t.right_le, pennant_on, pennant_on, pennant_on]
  exact Panel.ReindexedSystem.powers 2 P.D 1 (-1) _

lemma LogFlags.shift (g : LogFlags l K) (X : Slot 2 K n) (F) (i : ℤ) (h : X.GenL l F) :
    X.GenL l (F.shift i) := by
  obtain ⟨D,_,_,ne,hx,gen⟩ := g
  obtain ⟨_,d,_,hd,t,_⟩ := ratios ne hx
  obtain ⟨j,p⟩ := (gen d t).jumps_of_graph (chest_sum D) hd
  induction i using Int.induction_on with
  | zero => rwa [ModuleFlag.shift_zero]
  | succ i hi =>
    rw [add_comm, ModuleFlag.shift_add]
    exact unit_shift D p hi
  | pred i hi =>
    rw [sub_eq_add_neg, add_comm, ModuleFlag.shift_add]
    exact unit_shift D (negative D j) hi

end FormalFlags

theorem FormalFlags.finalize_graphs [Calendar] [FlagMinimality]
    (shift : ∀ l {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (F) (i : ℤ),
      X.GenL l F → X.GenL l (F.shift i))
    (supply : ∀ l (K : IntermediateField ℚ ℂ) [IsAlgClosed K],
      Algebra.trdeg ℚ K < Cardinal.aleph0 → ∃ S : Set K⟦X⟧, GraphSet l S ∧ FromLogRatios S) :
    Graphs where
  shift := shift
  supply := supply
  available _ {_} _ _ _ _ u s g _ := g.available u s
  is_graph {_} _ := ⟨fun _ => ModuleFlag.mem_graph, fun _ => ModuleFlag.mem_integral_graph⟩
  dense {_} _ w := w.dense
  not_morphism {_} _ U _ _ w := w.not_morphism U

theorem FormalFlags.graphs [Calendar] [MarkedBaseChange] [HodgeEstimate] [AlgebraicFlagLaws]
    [HodgeGenerationLaws] [FlagMinimality] [Laws]
    (geo : ∀ l (K : IntermediateField ℚ ℂ) [IsAlgClosed K],
      Algebra.trdeg ℚ K < Cardinal.aleph0 → LogFlags l K) :
    Graphs := by
  apply finalize_graphs
  · intro l K _ _ _ _ X
    exact (geo l K ((Calendar.nonempty K).mp ⟨X.D⟩)).shift X
  · intro l K _ h
    obtain ⟨D,ζ,r,ne,hx,gen⟩ := geo l K h
    obtain ⟨S,d,w,hd,t,p⟩ := ratios ne hx
    obtain ⟨V,s⟩ := (pennant D 0).exists_sum (pennant D 0)
    refine ⟨S,⟨w,?_⟩,ζ,r,d,hd,t,p⟩
    exact fun a ha => ⟨_,V,pennant_unit D,s,
      (gen d t).ratio (chest_sum D) s hd (gen _ (p a ha))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
