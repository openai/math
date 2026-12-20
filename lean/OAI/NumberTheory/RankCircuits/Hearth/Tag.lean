module
public import OAI.NumberTheory.RankCircuits.Hearth.Fuel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous Growth ScaleSeq
set_option synthInstance.maxSize 2048

namespace Raw

inductive Tag (k : Rack) where
  | idle
  | burn : Fuel k → ℝ → Tag k
  | pulse : k.Row → ℝ → k.Marker → Tag k

variable {k : Rack}

def Tag.Has : Tag k → k.Row → ℝ → Prop
  | .idle => fun _ _ => False
  | .burn f _ => f.Has
  | .pulse r t _ => fun i u => i = r ∧ u = t

def Tag.Strikes : Tag k → k.Marker → Prop
  | .pulse _ _ j => (· = j)
  | _ => fun _ => False

def Tag.OK (cap span : ℝ) : Tag k → Prop
  | .idle => True
  | .burn f c => f.OK cap ∧ span⁻¹ ≤ c ∧ c ≤ span
  | .pulse _ t _ => |t| ≤ cap

def Tag.Burning : Tag k → Prop
  | .burn .. => True | _ => False

def Tag.rename (d : Tag k) (g : k.Row → k.Row) : Tag k := match d with
  | .idle => .idle
  | .burn f c => .burn (f.map g (fun _ t => t)) c
  | .pulse r t j => .pulse (g r) t j

def Tag.data (r : k.Row) (j : k.Marker) : Tag k → Fuel k × ℝ × k.Marker
  | .idle => (.one r 0,0,j)
  | .burn f c => (f,c,j)
  | .pulse i t p => (.one i t,0,p)

end Raw

@[internal] def TagObj : Obj := ★[k := rack](Raw.Tag k)
abbrev Tag := TagObj.El

@[trop_unfold] abbrev burnCap : ℝˢ := Q 250
@[internal] def BurnOK (c : ℝˢ) : Prop := burnCap⁻¹ ≤ c ∧ c ≤ burnCap

theorem burnOK_one : BurnOK 1 := by constructor <;> trop

namespace Tag
variable (d : Tag) (f : Fuel) (c : ℝˢ)
variable (r : Row) (t : ℝˢ) (j : Marker)

@[internal] def idle : Tag := ★(.idle)
@[internal] def burn : Tag := ★(.burn f c)
@[internal] def pulse : Tag := ★(.pulse r t j)

theorem cases {motive : Tag → Prop} (d : Tag)
    (idle : motive .idle)
    (burn : ∀ f c, motive (.burn f c))
    (pulse : ∀ r t j, motive (.pulse r t j)) :
    motive d := by
  have h : d = .idle ∨ (∃ f c, d = .burn f c) ∨ ∃ r t j, d = .pulse r t j := by
    standardize; cases d <;> simp
  rcases h with rfl | ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩
  · exact idle
  · exact burn ..
  exact pulse ..

@[internal] def OK : Prop := ★[a:=clockCap,b:=burnCap](d.OK a b)
@[internal] def Has : Prop := ★(d.Has r t)
@[internal] def Uses : Prop := ∃ t, d.Has r t
@[internal] def Strikes : Prop := ★(d.Strikes j)
@[internal] def rename (g : Row ⟶ᵢ Row) : Tag := ★(d.rename g)

@[simp] theorem ok_idle : idle.OK := by standardize; trivial
@[simp] theorem ok_burn : (burn f c).OK ↔ f.OK ∧ BurnOK c := by standardize; rfl
@[simp] theorem ok_pulse : (pulse r t j).OK ↔ |t| ≤ clockCap := by standardize; rfl

@[simp] theorem has_idle : ¬idle.Has r t := by standardize; exact id
@[simp] theorem has_burn : (burn f c).Has r t ↔ f.Has r t := by standardize; rfl
@[simp] theorem has_pulse (i u) : (pulse r t j).Has i u ↔ i = r ∧ u = t := by standardize; rfl

@[simp] theorem uses_idle : ¬idle.Uses r := by simp [Uses]
@[simp] theorem uses_burn : (burn f c).Uses r ↔ f.Uses r := by simp [Uses,Fuel.Uses]
@[simp] theorem uses_pulse (i) : (pulse r t j).Uses i ↔ i = r := by simp [Uses]

@[simp] theorem strikes_idle : ¬idle.Strikes j := by standardize; exact id
@[simp] theorem strikes_burn : ¬(burn f c).Strikes j := by standardize; exact id
@[simp] theorem strikes_pulse (i) : (pulse r t j).Strikes i ↔ i = j := by standardize; rfl

@[simp] theorem rename_idle (g) : idle.rename g = idle := by standardize; rfl
@[simp] theorem rename_burn (g) : (burn f c).rename g = burn (f.rename g) c := by standardize; rfl
@[simp] theorem rename_pulse (g) : (pulse r t j).rename g = pulse (g r) t j := by standardize; rfl

theorem Has.uses {d r t} (h : Has d r t) : d.Uses r := ⟨_,h⟩

theorem OK.cap {d r t} (h : OK d) (m : d.Has r t) : |t| ≤ clockCap := by
  cases d using Tag.cases
  · simp at m
  · rw [ok_burn] at h; rw [has_burn] at m; exact h.1.cap m
  rw [ok_pulse] at h; rw [has_pulse] at m; rwa [m.2]

def baseRow : Row := Classical.choice (by
  have h := levelCount_pos; have g := copyCount_pos
  standardize with h g; exact ⟨⟨0,h⟩,false,0,g⟩)

@[internal] def Burning : Prop := ★(d.Burning)
@[internal] def batch : Fuel := ★[i:=baseRow,p:=wick 0]((d.data i p).1)
@[internal] def coeff : ℝˢ := ★[i:=baseRow,p:=wick 0]((d.data i p).2.1)
@[internal] def striker : Marker := ★[i:=baseRow,p:=wick 0]((d.data i p).2.2)

variable {α : Type*}

open Classical in
def fold (x : α) (b : Fuel → ℝˢ → α) (p : Row → ℝˢ → Marker → α) : α :=
  if d = idle then x else
  if d.Burning then b d.batch d.coeff else p d.batch.firstRow d.batch.firstTime d.striker

@[legal] theorem legal_fold {S : Space} [Law α S] : Legal (fold (α:=α)) := by unfold fold; legal

@[simp] theorem fold_idle (x : α) b p : idle.fold x b p = x := ite_eq_left rfl

@[simp] theorem fold_burn (x : α) b p : (burn f c).fold x b p = b f c := by
  have h : burn f c ≠ idle ∧ (burn f c).Burning ∧
      (burn f c).batch = f ∧ (burn f c).coeff = c := by
    standardize; exact ⟨by simp, trivial, rfl, rfl⟩
  simp [fold,h]

@[simp] theorem fold_pulse (x : α) b p : (pulse r t j).fold x b p = p r t j := by
  have h : pulse r t j ≠ idle ∧ ¬(pulse r t j).Burning ∧
      (pulse r t j).batch = .one r t ∧ (pulse r t j).striker = j := by
    standardize; exact ⟨by simp, id, rfl, rfl⟩
  simp [fold,h]

end Tag
end OAI.NumberTheory.RankCircuits.Hearth
