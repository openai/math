module
public import OAI.NumberTheory.RankCircuits.Hearth.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

open Igneous NSA

namespace Hearth

/-- Permutes row names preserving their type. -/
@[internal] def Keeps (g : Row ⟶ᵢ Row) : Prop :=
  (∀ x y, g x = g y → x = y) ∧
  (∀ x, rowLevel (g x) = rowLevel x) ∧
  (∀ x, rowBit (g x) = rowBit x)

variable {g : Row ⟶ᵢ Row}

theorem Keeps.inj (h : Keeps g) : Function.Injective g := fun {_ _} => h.1 _ _

theorem Keeps.level (h : Keeps g) : ∀ x, rowLevel (g x) = rowLevel x := h.2.1
theorem Keeps.bit (h : Keeps g) : ∀ x, rowBit (g x) = rowBit x := h.2.2

theorem Fuel.rename_self {f : Fuel} (h : ∀ x, f.Uses x → g x = x) : f.rename g = f := by
  cases f using Fuel.cases
  · rw [rename_one,h _ (by simp)]
  rw [rename_pair,h _ (by simp),h _ (by simp)]

theorem Fuel.ok_rename (f : Fuel) (h : Function.Injective g) : (f.rename g).OK ↔ f.OK := by
  cases f using Fuel.cases <;> simp [h.eq_iff]

theorem Fuel.total_rename {α : Type*} [Add α] (f : Fuel) (g) (k : Row → ℝˢ → α) :
    (f.rename g).total k = f.total (fun r => k (g r)) := by
  cases f using Fuel.cases <;> simp

theorem Fuel.shift_rename (f : Fuel) (g) (a) :
    (f.rename g).shift a = (f.shift a).rename g := by
  cases f using Fuel.cases <;> simp

theorem Tag.rename_self {d : Tag} (h : ∀ x, d.Uses x → g x = x) : d.rename g = d := by
  cases d using Tag.cases
  · rw [rename_idle]
  · simp only [uses_burn] at h
    rw [rename_burn,Fuel.rename_self h]
  rw [rename_pulse,h _ (by simp)]

end Hearth

namespace Harp.Instrument
open Hearth Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
variable (D : Instrument E V) (S : V.Pt)

/-- Fresh-copy symmetry via isometry of the arena object. -/
structure Recycles (g : Row ⟶ᵢ Row) (i : V.Aut) : Prop where
  keeps : Keeps g
  seed : i S = S
  cost (d : Tag) (X) : D.cost (d.rename g) (i X) = D.cost d X
  rate (f : Fuel) (X) : D.rate (f.rename g) (i X) = D.rate f X

def Recyclable : Prop := ∀ g, Keeps g → ∃ i, D.Recycles S g i

variable {D S} {g : Row ⟶ᵢ Row} {i : V.Aut}

namespace Recycles

theorem fire (h : D.Recycles S g i) (f : Fuel) (X) :
    D.fire (f.rename g) (i X) = D.fire f X := by
  simpa using h.cost (.burn f 1) X

variable [A.BoxCompact]

theorem prox_cost (h : D.Recycles S g i) (d : Tag) (w X) :
    i ((D.cost d).prox w X) = (D.cost (d.rename g)).prox w (fun k => i (X k)) :=
  Loss.map_prox _ _ _ _ _ (h.cost d)

theorem prox_fire (h : D.Recycles S g i) (f : Fuel) (w X) :
    i ((D.fire f).prox w X) = (D.fire (f.rename g)).prox w (fun k => i (X k)) :=
  Loss.map_prox _ _ _ _ _ (h.fire f)

theorem fixes (h : D.Recycles S g i) {p Y} (hy : D.Trail p S Y)
    (e : ∀ r, r ∈ p.rows → g r = r) :
    i Y = Y := by
  refine hy.aut i ?_ h.seed
  intro d hd X
  have r := h.cost d X
  rwa [Tag.rename_self (fun x a => e x (hd.2.1 _ a))] at r

end Recycles
end Harp.Instrument
end OAI.NumberTheory.RankCircuits
