module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Fee
public import OAI.NumberTheory.Langlands.Equip.EquipPlus

/-!
# Between large and small alphabets

Descent from a large pad to a smaller one. Pulling back positive
readings and body tests. We use this for comparing prefixes,
and, crucially, for return.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

structure Reduction (Q P : Pad) where
  map : ∀ n, Q.W n →+ P.W n
  surj (n) : Function.Surjective (map n)
  atIndex : ∀ n, P.κ n ≃ Q.κ n
  unit : Q.unit = P.unit

namespace Reduction

variable {P Q : Pad} (f : Reduction Q P) {I : Tags}

/-- Map repetitions. -/
def word (n) : Q.paper.Ω n →+ P.paper.Ω n where
  toFun w k := f.map n (w (f.atIndex n k))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

theorem word_surj (n) : Function.Surjective (f.word n) := by
  intro w
  choose v hv using fun k => f.surj n (w k)
  refine ⟨fun k => v ((f.atIndex n).symm k), funext fun k => ?_⟩
  change f.map n (v ((f.atIndex n).symm (f.atIndex n k))) = _
  rw [Equiv.symm_apply_apply]
  exact hv k

theorem equip (n) : Equip (f.word n) := .of_add (map_add _) (f.word_surj n)

def pre (r : Read P.paper I) : Read Q.paper I :=
  fun n i => (f.equip n).pre (r n i)

def pull (A : Pack P I) : Pack Q I := fun n i => (A n i).comap (f.map n)

def pullK (R : Kernel P) : Kernel Q := fun n => (R n).comap (f.map n)

def fee (F : Fee P) : Fee Q where
  base := f.pullK F.base
  reserve := f.pullK F.reserve
  le n _ hx := F.le n hx
  bonus := F.bonus

variable {T : Tube.{0}}

/-- Compatibility across the two pads. -/
def Sync (B : Sheet T Q.paper I) (S : Sheet T P.paper I) : Prop :=
  ∀ r, Near (B.ev (lit (f.pre r))) (S.ev (lit r))

end Reduction
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
