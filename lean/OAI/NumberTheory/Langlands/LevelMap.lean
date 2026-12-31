module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Proj
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Motion

/-!
# Base change of towers

Here data and transitions only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition

variable {R S : Arith} {P : PrimePlaces R} {G H : Type}
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

theorem extend {d : PrimeMotion P G} {e : PrimeMotion P H}
    {f : TimeGroup G →ₜ* TimeGroup H} (hf : d.Transition e f)
    (m : Arith.Map R S) (Q : PrimePlaces S) :
    (d.extend m Q).Transition (e.extend m Q) f :=
  ⟨hf.toTimePreserving, hf.event.mono fun _ h _ => h _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith Topology

variable {B : Base} (T : Tower B) (B' : Base) (m : Map B.R B'.R)

/-- The same tower with motions extended to a new base.
The compact group is definitionally unchanged. -/
@[instance_reducible]
def map : Tower B' where
  K := T.K
  motion q := (T.motion q).extend m B'.P

variable {T}

theorem Proj.extend {G : Type} [Group G] [TopologicalSpace G] {d : PrimeMotion B.P G}
    {f : T.Z →ₜ* TimeGroup G} (hf : T.Proj d f) :
    (T.map B' m).Proj (d.extend m B'.P) f :=
  let ⟨q, u, hu, e⟩ := hf
  ⟨q, u, hu.extend m B'.P, e⟩

namespace Level

/-- Corresponding level in the mapped tower. -/
@[instance_reducible]
def map : T.Level → (T.map B' m).Level
  | .lie q => .lie q
  | .full => .full

@[simp] theorem map_lie (q : LieQuotient T.K) :
    (lie q).map B' m = lie (T := T.map B' m) q := rfl

@[simp] theorem map_full :
    (full : T.Level).map B' m = full := rfl

variable (L M : T.Level)

@[simp] theorem map_le_map :
    L.map B' m ≤ M.map B' m ↔ L ≤ M := by cases L <;> cases M <;> rfl

theorem map_injective : Function.Injective (map B' m : T.Level → _) :=
  fun _ _ h => le_antisymm ((map_le_map ..).mp h.le) ((map_le_map ..).mp h.ge)

theorem map_surjective : Function.Surjective (map B' m : T.Level → _)
  | .lie q => ⟨.lie q, rfl⟩
  | .full => ⟨.full, rfl⟩

@[simp] theorem kernel_map : (L.map B' m).kernel = L.kernel := by cases L <;> rfl

/-- The level group doesn't change.

After cases on the level, `(L.map B' m).K` is definally `L.K` and this
identification reduces to `refl`. -/
@[instance_reducible]
def isoMap : (L : T.Level) → L.K ≃ₜ* (L.map B' m).K
  | .lie _ => ContinuousMulEquiv.refl _
  | .full => ContinuousMulEquiv.refl _

@[simp] theorem isoMap_proj (k : T.K) :
    L.isoMap B' m (L.proj k) = (L.map B' m).proj k := by cases L <;> rfl

end Level

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
