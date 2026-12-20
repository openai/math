module
public import OAI.NumberTheory.RankCircuits.Marker.Live

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous

namespace Raw

inductive Fuel (k : Rack) where
  | one : k.Row → ℝ → Fuel k
  | pair : k.Row → ℝ → k.Row → ℝ → Fuel k

variable {k : Rack}

def Fuel.Has : Fuel k → k.Row → ℝ → Prop
  | .one r t => fun i a => i = r ∧ a = t
  | .pair r t s u => fun i a => i = r ∧ a = t ∨ i = s ∧ a = u

def Fuel.OK (cap : ℝ) : Fuel k → Prop
  | .one _ t => |t| ≤ cap
  | .pair r t s u => r ≠ s ∧ |t| ≤ cap ∧ |u| ≤ cap

def Fuel.map (f : Fuel k) (g : k.Row → k.Row) (h : k.Row → ℝ → ℝ) : Fuel k :=
  match f with
  | .one r t => .one (g r) (h r t)
  | .pair r t s u => .pair (g r) (h r t) (g s) (h s u)

def Fuel.Multiple : Fuel k → Prop
  | .one .. => False | .pair .. => True

def Fuel.ends : Fuel k → (k.Row × ℝ) × (k.Row × ℝ)
  | .one r t => ((r,t),(r,t))
  | .pair r t s u => ((r,t),(s,u))

end Raw

@[internal] def FuelObj : Obj := ★[k := rack](Raw.Fuel k)
abbrev Fuel := FuelObj.El

namespace Fuel
set_option synthInstance.maxSize 2048
variable (f : Fuel) (r : Row) (t : ℝˢ) (s : Row) (u : ℝˢ)

@[internal] def one : Fuel := ★(.one r t)
@[internal] def pair : Fuel := ★(.pair r t s u)
@[internal] def Has : Prop := ★(f.Has r t)
@[internal] def Uses : Prop := ∃ t, f.Has r t
@[internal] def OK : Prop := ★[c := clockCap](f.OK c)

theorem cases {motive : Fuel → Prop} (f : Fuel)
    (one : ∀ r t, motive (.one r t))
    (pair : ∀ r t s u, motive (.pair r t s u)) :
    motive f := by
  have h : (∃ r t, f = .one r t) ∨ ∃ r t s u, f = .pair r t s u := by
    standardize; cases f <;> simp
  rcases h with ⟨r,t,rfl⟩ | ⟨r,t,s,u,rfl⟩
  · exact one ..
  exact pair ..

@[internal] def shift (a : ℝˢ) : Fuel := ★(f.map id (fun _ t => t+a))
@[internal] def rename (g : Row ⟶ᵢ Row) : Fuel := ★(f.map g (fun _ t => t))

@[internal] def Multiple : Prop := ★(f.Multiple)
@[internal] def firstRow : Row := ★(f.ends.1.1)
@[internal] def firstTime : ℝˢ := ★(f.ends.1.2)
@[internal] def lastRow : Row := ★(f.ends.2.1)
@[internal] def lastTime : ℝˢ := ★(f.ends.2.2)

@[simp] theorem ok_one : (one r t).OK ↔ |t| ≤ clockCap := by
  standardize; rfl
@[simp] theorem ok_pair : (pair r t s u).OK ↔ r ≠ s ∧ |t| ≤ clockCap ∧ |u| ≤ clockCap := by
  standardize; rfl
@[simp] theorem has_one (i a) :
    (one r t).Has i a ↔ i = r ∧ a = t := by standardize; rfl
@[simp] theorem has_pair (i a) :
    (pair r t s u).Has i a ↔ i = r ∧ a = t ∨ i = s ∧ a = u := by standardize; rfl
@[simp] theorem uses_one (i) : (one r t).Uses i ↔ i = r := by simp [Uses]
@[simp] theorem uses_pair (i) : (pair r t s u).Uses i ↔ i = r ∨ i = s := by simp [Uses, exists_or]
@[simp] theorem shift_one (a) : (one r t).shift a = .one r (t+a) := by standardize; rfl
@[simp] theorem shift_pair (a) : (pair r t s u).shift a = .pair r (t+a) s (u+a) := by standardize; rfl
@[simp] theorem rename_one (g) : (one r t).rename g = .one (g r) t := by standardize; rfl
@[simp] theorem rename_pair (g) : (pair r t s u).rename g = .pair (g r) t (g s) u := by standardize; rfl
@[simp] theorem multiple_one : ¬(one r t).Multiple := by standardize; exact id
@[simp] theorem multiple_pair : (pair r t s u).Multiple := by standardize; trivial
@[simp] theorem firstRow_one : (one r t).firstRow = r := by standardize; rfl
@[simp] theorem firstRow_pair : (pair r t s u).firstRow = r := by standardize; rfl
@[simp] theorem firstTime_one : (one r t).firstTime = t := by standardize; rfl
@[simp] theorem firstTime_pair : (pair r t s u).firstTime = t := by standardize; rfl
@[simp] theorem lastRow_one : (one r t).lastRow = r := by standardize; rfl
@[simp] theorem lastRow_pair : (pair r t s u).lastRow = s := by standardize; rfl
@[simp] theorem lastTime_one : (one r t).lastTime = t := by standardize; rfl
@[simp] theorem lastTime_pair : (pair r t s u).lastTime = u := by standardize; rfl

variable {f r t}

theorem Has.uses (h : f.Has r t) : f.Uses r := ⟨_,h⟩

theorem OK.cap (h : f.OK) (m : f.Has r t) : |t| ≤ clockCap := by
  cases f using Fuel.cases
  · rw [has_one] at m; rcases m with ⟨rfl,rfl⟩; exact (ok_one ..).mp h
  rw [ok_pair] at h; rw [has_pair] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.2.1
  exact h.2.2

variable (f)

theorem has_first : f.Has f.firstRow f.firstTime := by
  cases f using Fuel.cases <;> simp

@[simp] theorem shift_zero : f.shift 0 = f := by cases f using Fuel.cases <;> simp

theorem shift_shift (a b) : (f.shift a).shift b = f.shift (a+b) := by
  cases f using Fuel.cases <;> simp [add_assoc]

@[simp] theorem uses_shift (a) : (f.shift a).Uses r ↔ f.Uses r := by
  cases f using Fuel.cases <;> simp

theorem has_shift (a) : (f.shift a).Has r (t+a) ↔ f.Has r t := by
  cases f using Fuel.cases <;> simp

variable {α : Type*}
open Classical in
def fold (a : Row → ℝˢ → α) (b : Row → ℝˢ → Row → ℝˢ → α) : α :=
  if f.Multiple then b f.firstRow f.firstTime f.lastRow f.lastTime else a f.firstRow f.firstTime

@[legal] theorem legal_fold {S : Space} [Law α S] : Legal (fold (α:=α)) := by unfold fold; legal
variable (r t)
@[simp] theorem fold_one (a b) : (one r t).fold (α:=α) a b = a r t := by simp [fold]
@[simp] theorem fold_pair (a b) : (pair r t s u).fold (α:=α) a b = b r t s u := by simp [fold]

variable [Add α]

def total (g : Row → ℝˢ → α) : α :=
  f.fold g (fun i a j b => g i a + g j b)

@[simp] theorem total_one (g) : (one r t).total (α:=α) g = g r t := by simp [total]
@[simp] theorem total_pair (g) : (pair r t s u).total (α:=α) g = g r t + g s u := by simp [total]

theorem total_mono [Preorder α] [AddLeftMono α] [AddRightMono α]
    {g h : Row → ℝˢ → α} (hle : ∀ i a, f.Has i a → g i a ≤ h i a) :
    f.total g ≤ f.total h := by
  cases f using Fuel.cases
  · rw [total_one,total_one]
    apply hle; simp
  rw [total_pair,total_pair]
  exact add_le_add (hle _ _ (by simp)) (hle _ _ (by simp))

theorem total_congr {g h : Row → ℝˢ → α} (he : ∀ i a, f.Has i a → g i a = h i a) :
    f.total g = f.total h := by
  cases f using Fuel.cases
  · rw [total_one,total_one]
    apply he; simp
  rw [total_pair,total_pair]
  exact congrArg₂ _ (he _ _ (by simp)) (he _ _ (by simp))

theorem total_shift (a) (g : Row → ℝˢ → α) :
    (f.shift a).total g = f.total (fun i t => g i (t+a)) := by
  cases f using Fuel.cases <;> simp

end Fuel
end OAI.NumberTheory.RankCircuits.Hearth
