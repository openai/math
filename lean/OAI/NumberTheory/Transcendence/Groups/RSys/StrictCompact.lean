module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Strict
import OAI.NumberTheory.Transcendence.Groups.GLCompact
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic

/-!
# Compactness for strict slots

* Infinite criteria for a slot to act trivially on an object reduce
  to finite criteria.
* The range of slots on any object is already a closed subgroup
  defined over the rationals.
* So, if the jumps are among the slots, the group is exactly given
  by slots.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred.StrictSlots

open Matrix Set

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {p : Pred K I} (h : p.StrictSlots)
variable {X : RSys K I n} (hX : p X)
include h hX

theorem finite_trivial {J : Type*} (y : J → p.Obj)
    (hy : ∀ i, (∀ j, (y j).sys.T i = 1) → X.T i = 1) :
    ∃ s : Finset J, ∀ i, (∀ j ∈ s, (y j).sys.T i = 1) → X.T i = 1 := by
  obtain ⟨t, ht, ht', ht''⟩ :=
    p.slotDiagram.finite_fixed (algebraMap ℚ ℂ) ⟨X, hX⟩ (range y) (by
      intro g hg hg'
      obtain ⟨i, hi⟩ := h g hg
      exact (hi _).trans (hy i (fun j ↦ (hi _).symm.trans (hg' _ (mem_range_self j)))))
  rw [← image_univ] at ht'
  obtain ⟨s, -, hs, he⟩ := ht.exists_subset_finite_image_eq ht'
  exact ⟨hs.toFinset, fun i hi ↦ ht'' _ (p.slotDiagram_holds i)
    (by rw [← he]; rintro _ ⟨j, hj, rfl⟩; exact hi j (by simpa))⟩

theorem subgroup :
    ∃ G : Subgroup (GL n ℂ),
      ZClosed (G : Set (GL n ℂ)) ∧ DefinedOver ℚ (G : Set (GL n ℂ)) ∧
      (G : Set (GL n ℂ)) = range X.T := by
  let v : Unit → p.Obj := fun _ ↦ ⟨X, hX⟩
  let f : GL n ℂ →* (∀ i, GL (v i).idx ℂ) := MonoidHom.pi fun _ ↦ MonoidHom.id _
  have hf : Regular f := regular_pi fun _ ↦ regular_id
  have hd : EquivariantOver ℚ f := fun _ _ _ ↦ rfl
  refine ⟨(p.slotDiagram.image (algebraMap ℚ ℂ) v).comap f,
    (p.slotDiagram.zClosed_image _ _).preimage hf,
    (p.slotDiagram.definedOver_image _).preimage hd, ?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨x, hx, eq⟩ := p.slotDiagram.mem_image.mp hg
    obtain ⟨i, hi⟩ := h _ hx
    exact ⟨i, (hi _).symm.trans (congrFun eq ())⟩
  · rintro ⟨i, rfl⟩
    exact (p.slotDiagram_holds i).mem_image v

theorem zClosed_range : ZClosed (range X.T) := by
  obtain ⟨_, h', -, he⟩ := h.subgroup hX
  exact he ▸ h'

theorem definedOver_range : DefinedOver ℚ (range X.T) := by
  obtain ⟨_, -, h', he⟩ := h.subgroup hX
  exact he ▸ h'

theorem group_eq (hj : ∀ σ, Fixes σ K → X.jump σ ∈ range X.T) :
    (X.group : Set (GL n ℂ)) = range X.T := by
  refine le_antisymm ?_ (range_subset_iff.mpr X.T_mem_group)
  obtain ⟨G, hG, hd, he⟩ := h.subgroup hX
  rw [← he]
  apply X.group_minimal hG hd
  intro i
  change _ ∈ (G : Set (GL n ℂ))
  rw [he]
  cases i with
  | inl i => exact mem_range_self i
  | inr σ => exact hj _ σ.prop

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred.StrictSlots
