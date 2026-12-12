module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.HeightSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.G.PeriodField
public import OAI.NumberTheory.Transcendence.MumfordTate.G.HeightDefs
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# From the comparison matrix estimate to the period estimate

As in P1 §D.5, the approach is by resultants (`Arith.FiniteTransfer`).
Here the reduction from the full period field to a single matrix estimate
and that general transfer. We even reduce to matrices coming from systems
over ℚ (`GeoClosed` includes the descent up to subquotients).
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Groups Arith IntermediateField

namespace D

theorem HeightResults.of_fdt [FiniteTransfer] {P : IntermediateField qbar ℂ}
    (h : FiniteDiophantineType (P : Set ℂ)) : HeightResults P := by
  have tuple (ι : Type) [Finite ι] (x : ι → ℂ) (hx : ∀ i, IsAlgebraic P (x i)) :
      HasFiniteMeasure x :=
    h.algebraicClosure ι x (fun i ↦ mem_algebraicClosure_iff.mpr (hx i))
  exact {
    boxes := fun _ _ _ hx ↦ (tuple _ _ hx).boxes
    branches := fun _ _ _ hx ↦ (tuple _ _ hx).finiteBranches
    integers := fun _ _ _ hx ↦ (hasFiniteMeasure_iff_int _).mp (tuple _ _ hx)
    type := h.algebraicClosure
  }

theorem HeightResults.mono {P Q : IntermediateField qbar ℂ}
    (h : HeightResults P) (hQP : Q ≤ P) : HeightResults Q where
  boxes _ _ _ hx := h.boxes _ _ (fun i ↦ (hx i).mono_base hQP)
  branches _ _ _ hx := h.branches _ _ (fun i ↦ (hx i).mono_base hQP)
  integers _ _ _ hx := h.integers _ _ (fun i ↦ (hx i).mono_base hQP)
  type := h.type.mono (acl_mono hQP)

end D

variable [FiniteTransfer] {geo : GeoPred}

/-- First take periods of systems over ℚ. -/
theorem HeightAll.bot (h : HeightAll geo) (hc : GeoClosed geo) :
    FiniteDiophantineType ((geo ⊥).periodField : Set ℂ) := by
  intro ι _ x hx
  obtain ⟨n, X, hX, hx'⟩ := (hc.tens ⊥).capture_periodField x hx
  refine (h X hX).measure.fdt_adjoin ι x ?_
  have : (matrixField (⊥ : IntermediateField ℚ ℂ) X.P).restrictScalars ℚ ≤
      adjoin ℚ (Set.range (glEntries X.P)) := by
    change adjoinSet (⊥ : IntermediateField ℚ ℂ) (Set.range fun ij : n × n ↦ X.P ij.1 ij.2) ≤ _
    rw [adjoinSet_bot]
    exact adjoin.mono _ _ _ (by rintro _ ⟨⟨i,j⟩, rfl⟩; exact ⟨(false,i,j), rfl⟩)
  exact fun i ↦ this (hx' i)

theorem HeightAll.periodField (h : HeightAll geo) (hc : GeoClosed geo) :
    D.HeightResults geo.periodField := by
  let K := ((geo ⊥).periodField).restrictScalars ℚ
  have hK : FiniteDiophantineType (K.acl : Set ℂ) :=
    FiniteTransfer.algebraicClosure (F := K) (h.bot hc)
  refine .of_fdt (hK.mono ?_)
  rw [hc.periodField_eq_adjoin_bot]
  change qbar.adjoinSet (K : Set ℂ) ≤ K.acl
  exact adjoinSet_le_iff.mpr ⟨acl_bot.symm.le.trans (acl_mono bot_le), K.le_acl⟩

end OAI.NumberTheory.Transcendence.MumfordTate
