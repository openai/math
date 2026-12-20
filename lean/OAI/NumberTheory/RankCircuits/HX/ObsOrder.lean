module
public import OAI.NumberTheory.RankCircuits.HX.Obs

/-!
# Orders at varying precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

/-- Inclusion tested at precision s. The axioms refer only to top
specializing down; later the Vanish criterion means more generally we
can move from any observation to any coarser one. -/
class ObsOrder (L : Type*) (G : outParam Scale) [LE L] where
  holds : Obs G → L → L → Prop
  holdsTop (u v) : holds ⊤ u v ↔ u ≤ v
  spec (s) {u v} : u ≤ v → holds s u v
  transitive (s) {u v w} : holds s u v → holds s v w → holds s u w

variable {L : Type*} {G : Scale} [PartialOrder L] [ObsOrder L G]
variable {s : Obs G} {u v w : L}

def LeAt (s : Obs G) (u v : L) : Prop := ObsOrder.holds s u v
def EqAt (s : Obs G) (u v : L) : Prop := LeAt s u v ∧ LeAt s v u

scoped notation:50 u:51 " ⊆[" s "] " v:51 => LeAt s u v
scoped notation:50 u:51 " ≡[" s "] " v:51 => EqAt s u v


@[simp] theorem leAt_top : u ⊆[⊤] v ↔ u ≤ v := ObsOrder.holdsTop ..
@[simp] theorem eqAt_top : u ≡[⊤] v ↔ u = v := by
  simp [EqAt, le_antisymm_iff]

theorem LeAt.of_le (h : u ≤ v) : u ⊆[s] v := ObsOrder.spec s h

@[simp, refl] theorem LeAt.refl (u : L) : u ⊆[s] u := .of_le le_rfl

theorem LeAt.trans (h : u ⊆[s] v) (g : v ⊆[s] w) : u ⊆[s] w :=
  ObsOrder.transitive s h g

theorem LeAt.antisymm (h : u ⊆[s] v) (g : v ⊆[s] u) : u ≡[s] v := ⟨h,g⟩

@[simp, refl] theorem EqAt.refl (u : L) : u ≡[s] u := ⟨.refl _,.refl _⟩

@[symm] theorem EqAt.symm (h : u ≡[s] v) : v ≡[s] u := ⟨h.2,h.1⟩

theorem EqAt.trans (h : u ≡[s] v) (g : v ≡[s] w) : u ≡[s] w :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

instance : Trans (LeAt s) (LeAt s) (LeAt (L := L) s) := ⟨LeAt.trans⟩
instance : Trans (EqAt s) (EqAt s) (EqAt (L := L) s) := ⟨EqAt.trans⟩

instance : Trans (LeAt s) (EqAt s) (LeAt (L := L) s) := ⟨fun h g => h.trans g.1⟩
instance : Trans (EqAt s) (LeAt s) (LeAt (L := L) s) := ⟨fun h g => h.1.trans g⟩
instance : Trans (LeAt s) (· ≤ ·) (LeAt (L := L) s) := ⟨fun h g => h.trans (.of_le g)⟩
instance : Trans (· ≤ ·) (LeAt s) (LeAt (L := L) s) := ⟨fun h g => (LeAt.of_le h).trans g⟩

end OAI.NumberTheory.RankCircuits.HX
