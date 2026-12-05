module
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homotopy.Basic

namespace OAI

/-!
Unbundled shorthand for (continuous) nullhomotopy with specified endpoint 1.
-/

@[expose] public section

namespace Yamabe.TorusCap

open scoped unitInterval

variable {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G]
  [TopologicalSpace H]

/-- A map with values in a topological group is continuously homotopic to 1. -/
def HomotopicToOne [One G] (f : X → G) : Prop :=
  ∃ F : I × X → G, Continuous F ∧ (∀ x, F (0, x) = f x) ∧ (∀ x, F (1, x) = 1)

namespace HomotopicToOne

section
variable [One G] [One H] {f f' : X → G}

theorem continuous (hf : HomotopicToOne f) : Continuous f := by
  obtain ⟨F, c, hf, _⟩ := hf
  rw [← funext hf]
  exact c.comp (continuous_const.prodMk continuous_id)

theorem congr (hf : HomotopicToOne f) (e : ∀ x, f x = f' x) : HomotopicToOne f' :=
  funext e ▸ hf

theorem one : HomotopicToOne (fun _ : X => (1 : G)) :=
  ⟨_, continuous_const, fun _ => rfl, fun _ => rfl⟩

theorem comp (hf : HomotopicToOne f) {g : Y → X} (cg : Continuous g) : HomotopicToOne (f ∘ g) := by
  obtain ⟨F, c, h, k⟩ := hf
  exact ⟨_, c.comp (continuous_fst.prodMk (cg.comp continuous_snd)),
    fun _ => h _, fun _ => k _⟩

/-- Postcompose by a family of continuous maps preserving 1 (e.g. changing frame). -/
theorem map (hf : HomotopicToOne f) {g : X → G → H} (cg : Continuous ↿g) (hg : ∀ x, g x 1 = 1) :
    HomotopicToOne (fun x => g x (f x)) := by
  obtain ⟨F, c, h, k⟩ := hf
  exact ⟨fun tx => g tx.2 (F tx), cg.comp (continuous_snd.prodMk c),
    fun x => congrArg (g x) (h x), fun x => (congrArg (g x) (k x)).trans (hg x)⟩

theorem iff_homotopic (f : C(X, G)) :
    HomotopicToOne (⇑f) ↔ f.Homotopic (ContinuousMap.const X 1) := by
  constructor
  · rintro ⟨F, c, h, k⟩
    exact ⟨⟨⟨F, c⟩, h, k⟩⟩
  · rintro ⟨F⟩
    exact ⟨F, map_continuous F, F.apply_zero, F.apply_one⟩

theorem of_homotopy (hf : HomotopicToOne f) (F : I × X → G) (c : Continuous F)
    (h : ∀ x, F (0, x) = f' x) (k : ∀ x, F (1, x) = f x) : HomotopicToOne f' := by
  have cf' : Continuous f' := by
    rw [← funext h]
    exact c.comp (continuous_const.prodMk continuous_id)
  exact (iff_homotopic ⟨_, cf'⟩).mpr
    (ContinuousMap.Homotopic.trans ⟨⟨⟨F, c⟩, h, k⟩⟩
      ((iff_homotopic ⟨_, hf.continuous⟩).mp hf))

end

section
variable [Group G] [IsTopologicalGroup G] {f g : X → G}

theorem mul (hf : HomotopicToOne f) (hg : HomotopicToOne g) : HomotopicToOne
    (fun x => f x * g x) := by
  obtain ⟨F, c, h, k⟩ := hf
  obtain ⟨F', c', h', k'⟩ := hg
  refine ⟨fun tx => F tx * F' tx, c.mul c', ?_, ?_⟩ <;> intro x
  · simp only [h, h']
  · simp only [k, k', mul_one]

theorem inv (hf : HomotopicToOne f) : HomotopicToOne (fun x => (f x)⁻¹) :=
  hf.map (g := fun _ x => x⁻¹) continuous_snd.inv (fun _ => inv_one)

end

end HomotopicToOne
end Yamabe.TorusCap

end

end OAI
