module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-!
# Full slot restriction

Restricting the extra operators along `r : J → I` can shrink
the group (equivalently: may create new subobjects in tensor constructions).
Call the system `FullOn r` if the group does *not* shrink. We also consider
predicates throughout which this holds (`Pred.FullOn`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

variable {K : IntermediateField ℚ ℂ} {I J : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
variable (X : RSys K I n) (p : Pred K I) (r : J → I)

/-- The system retains the same group on restricting slots along r. -/
def FullOn : Prop := X.group = (X.restrict K r).group

theorem fullOn_iff : X.FullOn r ↔ ∀ i, X.T i ∈ (X.restrict K r).group :=
  ⟨fun h i => (show X.group = _ from h) ▸ X.T_mem_group i,
    fun h => le_antisymm
      (X.group_le (X.restrict K r).zClosed_group (X.restrict K r).definedOver_group
        h (fun _ hσ => (X.restrict K r).jump_mem_group hσ))
      (X.group_restrict_le le_rfl r)⟩

variable {X r}

theorem FullOn.group_eq (h : X.FullOn r) : X.group = (X.restrict K r).group := h

theorem FullOn.mem (h : X.FullOn r) (i : I) : X.T i ∈ (X.restrict K r).group :=
  (X.fullOn_iff r).mp h i

theorem FullOn.torsor_eq (h : X.FullOn r) : X.torsor = (X.restrict K r).torsor := by
  rw [torsor_eq_image, torsor_eq_image, h.group_eq]
  rfl

theorem FullOn.generic (h : X.FullOn r) (hg : (X.restrict K r).Generic) : X.Generic := by
  rw [Generic, h.torsor_eq]
  exact hg

theorem fullOn_comp {J' : Type*} (r' : J' → J) :
    X.FullOn (r ∘ r') ↔ X.FullOn r ∧ (X.restrict K r).FullOn r' := by
  rw [FullOn, ← restrict_restrict K X]
  have h₁ := X.group_restrict_le (L := K) le_rfl r
  have h₂ := (X.restrict K r).group_restrict_le (L := K) le_rfl r'
  exact ⟨fun h => ⟨le_antisymm (h.le.trans h₂) h₁, le_antisymm (h₁.trans h.le) h₂⟩,
    fun h => h.1.group_eq.trans h.2.group_eq⟩

namespace Pred

variable (r)

/-- The systems satisfying p retain their groups on restricting slots along r. -/
def FullOn : Prop :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → X.FullOn r

/-- Image under slot restriction. -/
def image : Pred K J :=
  fun ⦃a⦄ _ _ Y => ∃ X : RSys K I a, p X ∧ X.restrict K r = Y


theorem image_le_iff {q : Pred K J} : p.image r ≤ q ↔
    ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → q (X.restrict K r) := by
  constructor
  · exact fun h _ _ _ _ hx => h _ _ _ _ ⟨_, hx, rfl⟩
  · rintro h _ _ _ _ ⟨_, hx, rfl⟩
    exact h hx

theorem image_comp {J' : Type*} (r' : J' → J) :
    p.image (r ∘ r') = (p.image r).image r' := by
  apply le_antisymm
  · rw [image_le_iff]
    exact fun _ _ _ _ hx => ⟨_, ⟨_, hx, rfl⟩, rfl⟩
  · rintro _ _ _ _ ⟨_, ⟨_, hx, rfl⟩, rfl⟩
    exact ⟨_, hx, rfl⟩

theorem image_sup (q : Pred K I) :
    image (p ⊔ q) r = p.image r ⊔ q.image r := by
  apply le_antisymm
  · rw [image_le_iff]
    rintro _ _ _ _ (hp | hq)
    · exact Or.inl ⟨_, hp, rfl⟩
    · exact Or.inr ⟨_, hq, rfl⟩
  · rw [sup_le_iff, image_le_iff, image_le_iff]
    exact ⟨fun _ _ _ _ hp => ⟨_, Or.inl hp, rfl⟩, fun _ _ _ _ hq => ⟨_, Or.inr hq, rfl⟩⟩


theorem image_generate_le : p.Generate.image r ≤ (p.image r).Generate :=
  (image_le_iff _ _).mpr fun _ _ _ _ hx =>
    hx.restrict le_rfl r (fun _ _ _ _ h => .of ⟨_, h, rfl⟩)

variable {p r} {q : Pred K I}

theorem image_mono (h : p ≤ q) : p.image r ≤ q.image r :=
  (image_le_iff _ _).mpr fun _ _ _ _ hx => ⟨_, h _ _ _ _ hx, rfl⟩

theorem FullOn.mono (hq : q.FullOn r) (h : p ≤ q) : p.FullOn r :=
  fun _ _ _ _ hx => hq (h _ _ _ _ hx)

end Pred

end OAI.NumberTheory.Transcendence.Groups.RSys
