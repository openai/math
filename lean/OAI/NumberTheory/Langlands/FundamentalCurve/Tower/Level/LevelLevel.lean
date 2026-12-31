module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelTower

/-! Index type for uniform constructions at Lie stages and at the full level. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Function Topology

variable {B : Base}

/-- Either a Lie quotient or the formal full level. -/
inductive Level (T : Tower B)
  | lie (q : LieQuotient T.K)
  | full

namespace Level

variable {T : Tower B} {q r : LieQuotient T.K} {L M N : T.Level}

def le : T.Level → T.Level → Prop
  | .lie q, .lie r => q ≤ r
  | .full, .lie _ => False
  | _, .full => True

instance : LE T.Level := ⟨le⟩

@[simp] theorem lie_le_lie : lie q ≤ lie r ↔ q ≤ r := Iff.rfl

@[simp] theorem le_full (L : T.Level) : L ≤ full := by cases L <;> trivial

@[simp] theorem not_full_le_lie : ¬full ≤ lie q := id

instance : PartialOrder T.Level where
  le_refl L := by cases L <;> simp
  le_trans L M N := by
    cases L <;> cases M <;> cases N <;> simp
    exact le_trans
  le_antisymm L M := by
    cases L <;> cases M <;> simp
    exact le_antisymm

instance : SemilatticeSup T.Level where
  sup L M := match L,M with
    | lie q, lie r => lie (q ⊔ r)
    | _,_ => full
  le_sup_left L M := by cases L <;> cases M <;> simp
  le_sup_right L M := by cases L <;> cases M <;> simp
  sup_le L M N := by
    cases L <;> cases M <;> cases N <;> simp
    exact And.intro

instance : OrderTop T.Level where
  top := full
  le_top := le_full

instance : OrderBot T.Level where
  bot := lie ⊥
  bot_le L := by cases L <;> simp

@[simp] theorem sup_lie : lie q ⊔ lie r = lie (q ⊔ r) := rfl

/-- Compact factor. -/
@[instance_reducible] def K : T.Level → Type
  | lie q => q.G
  | full => T.K

/-- Group of motions. -/
abbrev Z (L : T.Level) := TimeGroup L.K

instance : (L : T.Level) → Group L.K
  | lie q => inferInstanceAs (Group q.G)
  | full => inferInstanceAs (Group T.K)

instance : (L : T.Level) → TopologicalSpace L.K
  | lie q => inferInstanceAs (TopologicalSpace q.G)
  | full => inferInstanceAs (TopologicalSpace T.K)

instance : (L : T.Level) → MeasurableSpace L.K
  | lie q => inferInstanceAs (MeasurableSpace q.G)
  | full => inferInstanceAs (MeasurableSpace T.K)

instance : IsTopologicalGroup L.K := by
  cases L with
  | lie q => exact inferInstanceAs (IsTopologicalGroup q.G)
  | full => exact inferInstanceAs (IsTopologicalGroup T.K)

instance : BorelSpace L.K := by
  cases L with
  | lie q => exact inferInstanceAs (BorelSpace q.G)
  | full => exact inferInstanceAs (BorelSpace T.K)

instance : T2Space L.K := by
  cases L with
  | lie q => exact inferInstanceAs (T2Space q.G)
  | full => exact inferInstanceAs (T2Space T.K)

instance : CompactSpace L.K := by
  cases L with
  | lie q => exact inferInstanceAs (CompactSpace q.G)
  | full => exact inferInstanceAs (CompactSpace T.K)

instance [SecondCountableTopology T.K] : SecondCountableTopology L.K := by
  cases L with
  | lie q => exact inferInstanceAs (SecondCountableTopology q.G)
  | full => exact inferInstanceAs (SecondCountableTopology T.K)

/-- The projection to a level. -/
@[instance_reducible] def proj : (L : T.Level) → (T.K →ₜ* L.K)
  | lie q => q.proj
  | full => .id _

theorem proj_surjective (L : T.Level) : Surjective L.proj := by
  cases L with
  | lie q => exact q.proj_surjective
  | full => exact fun x => ⟨x,rfl⟩

theorem isQuotientMap_proj (L : T.Level) : IsQuotientMap L.proj := by
  cases L with
  | lie q => exact q.isQuotientMap_proj
  | full => exact .id

/-- Kernel subgroup. -/
@[instance_reducible] def kernel : T.Level → Subgroup T.K
  | lie q => q.kernel
  | full => ⊥

@[simp] theorem ker_proj (L : T.Level) : L.proj.toMonoidHom.ker = L.kernel := by
  cases L with
  | lie q => exact q.ker_proj
  | full => ext x; exact Iff.rfl

instance : L.kernel.Normal := by rw [← ker_proj]; infer_instance

theorem proj_eq_one (L : T.Level) (k : T.K) : L.proj k = 1 ↔ k ∈ L.kernel := by
  rw [← ker_proj]; rfl

theorem proj_eq (L : T.Level) (k l : T.K) : L.proj k = L.proj l ↔ k / l ∈ L.kernel := by
  rw [← proj_eq_one, map_div, div_eq_one]

theorem isClosed_kernel (L : T.Level) : IsClosed (L.kernel : Set T.K) := by
  have h : (L.kernel : Set T.K) = {k | L.proj k = 1} := Set.ext fun k => (L.proj_eq_one k).symm
  rw [h]
  exact isClosed_eq (map_continuous _) continuous_const

theorem kernel_anti : Antitone (kernel : T.Level → Subgroup T.K) := by
  rintro (_|_) (_|_) h
  · exact LieQuotient.le_iff.mp h
  · exact bot_le
  · exact False.elim h
  · exact le_refl _

@[simp] theorem kernel_sup (L M : T.Level) :
    (L ⊔ M).kernel = L.kernel ⊓ M.kernel := by
  cases L <;> cases M
  · exact LieQuotient.kernel_sup _ _
  · exact (inf_bot_eq _).symm
  · exact (bot_inf_eq _).symm
  · exact (bot_inf_eq _).symm

/-- Transition map, finer to coarser. -/
@[instance_reducible] def projOfLE : {L M : T.Level} → (L ≤ M) → (M.K →ₜ* L.K)
  | _, full, _ => proj _
  | lie _, lie _, h => LieQuotient.projOfLE h
  | full, lie _, h => False.elim h

@[simp] theorem projOfLE_proj (h : L ≤ M) (k : T.K) :
    projOfLE h (M.proj k) = L.proj k := by
  cases M with
  | full => cases L <;> rfl
  | lie r =>
    cases L with
    | full => exact False.elim h
    | lie q => exact LieQuotient.projOfLE_proj (show q ≤ r from h) _

theorem projOfLE_surjective (h : L ≤ M) : Surjective (projOfLE h) := by
  intro x
  obtain ⟨k,rfl⟩ := L.proj_surjective x
  exact ⟨_, projOfLE_proj h k⟩

@[simp] theorem projOfLE_refl (h : L ≤ L) (x : L.K) : projOfLE h x = x := by
  obtain ⟨k,rfl⟩ := L.proj_surjective x
  rw [projOfLE_proj]

@[simp] theorem projOfLE_projOfLE (h : L ≤ M) (h' : M ≤ N) (x : N.K) :
    projOfLE h (projOfLE h' x) = projOfLE (h.trans h') x := by
  obtain ⟨k,rfl⟩ := N.proj_surjective x
  simp

end Level
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
