module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Inertia
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Overlay

/-!
# The standard span indexing category (two layers of motions)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory

/-- Index construction. Objects index a span with deletion on two legs.
Left is B⁺, right is the standard stage, middle maps to both. -/
inductive Shape where
  | left
  | mid (S : Cof)
  | right (S : Cof)

namespace Shape

def ok : Shape → Shape → Prop
  | left,left => True
  | mid _,left => True
  | mid S,mid T | mid S,right T | right S,right T => S.val ⊆ T.val
  | _,_ => False

@[ext] structure Step (i j) : Type where
  ok : ok i j

instance : SmallCategory Shape where
  Hom := Step
  id i := ⟨by cases i <;> simp [ok]⟩
  comp {i j l} f g := ⟨by
    have h := f.ok; have k := g.ok
    cases i <;> cases j <;> cases l <;> simp only [ok] at h k ⊢ <;>
      first | trivial | exact h.trans k⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev Time := Multiplicative ℝ

abbrev times : Groups Shape where
  G _ := Time
  map _ := .id _
  id _ _ := rfl
  comp _ _ _ := rfl

/-- Include time actions in the index category. -/
abbrev Timed := times.Total

variable (K : Type) [Group K]

abbrev compact : Shape → Type
  | left | mid _ => K
  | right _ => Unit

instance : (i : Shape) → Group (compact K i)
  | left | mid _ => inferInstanceAs (Group K)
  | right _ => inferInstanceAs (Group Unit)

def fromK : (i : Shape) → K →* compact K i
  | left | mid _ => .id _
  | right _ => 1

def toK : (i : Shape) → compact K i →* K
  | left | mid _ => .id _
  | right _ => 1

theorem pass (i j) (h : ok i j) (k) :
    fromK K j (toK K i (fromK K i k)) = fromK K j k := by
  cases i <;> cases j <;> first | rfl | cases h

abbrev vertical : Groups Timed where
  G i := compact K i.obj
  map {i j} _ := (fromK K j.obj).comp (toK K i.obj)
  id i _ := by obtain ⟨(_|_|_)⟩ := i <;> rfl
  comp _ g _ := (pass _ _ _ g.base.ok _).symm

/-- Also include the vertical motions (compact group actions, treated as discrete). -/
abbrev Action := (vertical K).Total

abbrev index (i : Shape) : Action K := ⟨⟨i⟩⟩

abbrev Arrow (i j : Shape) := index K i ⟶ index K j

abbrev arrow {i j} (h : ok i j) (t : Time) (k : compact K j) : Arrow K i j :=
  ⟨⟨⟨h⟩,t⟩,k⟩

end Shape
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
