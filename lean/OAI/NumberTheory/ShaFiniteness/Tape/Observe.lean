module

public import OAI.NumberTheory.ShaFiniteness.Tape.Module

/-!
# Exhaustion for families of digit images

For modules of sections, consider their images in different finite-digit windows.
Independence ensures that imposing membership conditions costs, in the limit of large
width, the sum of the individual costs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Square
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {D : Script} (S : Square D)

/-- Digit observations, compatible with prefixes; zero condition stable under scalars. -/
structure Observe where
  obj : S.W.C.Obj
  e (w) : (S.V w).obj ⟶ₒ obj
  pre {v w} (h : v ≤ w) : (e w).comp (S.send 1 v w) = e v
  mod : S.Module (fun w => (e w).ker)

namespace Observe

variable {S}
variable (A B : S.Observe)

def image (T : S.Sections) := ⨆ w, (A.e w).map (T w)

def test (X : A.obj.Cut) : S.Sections := fun w => (A.e w).comap X

theorem image_mono : Monotone A.image :=
  fun _ _ h => iSup_mono fun w => Hom.map_mono _ (h w)

theorem le_image (T w) : (A.e w).map (T w) ≤ A.image T :=
  le_iSup (fun w => (A.e w).map (T w)) w

theorem test_mono : Monotone A.test := fun _ _ h _ => Hom.comap_mono _ h

/-- Even upon imposing the zero condition at the second observation, the first
image is unchanged. -/
def Separates : Prop :=
  ∀ T, S.Module T → A.image (T ⊓ B.test ⊥) = A.image T

theorem separates_scalar {f : D.R} (hf : f.Good D.n) (hsc : f.Scalar)
    (ha : ∀ v w, v + f.cost D.n ≤ w → (A.e w).comp (S.send f v w) = A.e v)
    (hb : ∀ v w, v + f.cost D.n ≤ w → (B.e w).comp (S.send f v w) = 0) :
    A.Separates B := by
  intro T hT
  refine le_antisymm (A.image_mono inf_le_left) (iSup_le fun v => ?_)
  rw [← ha v _ le_rfl, Hom.comp_map]
  refine (Hom.map_mono _ ?_).trans (A.le_image _ _)
  refine le_inf (hT hf hsc le_rfl) ((Hom.gc ..).mp ?_)
  rw [← Hom.comp_map, hb _ _ le_rfl]
  simp

variable {ι : Type*} (P : ι → S.Observe)

/-- Simultaneous conditions. -/
def tests (X : ∀ i, (P i).obj.Cut) (s : Finset ι) : S.Sections :=
  ⨅ i ∈ s, (P i).test (X i)

theorem module_tests_bot (s) : S.Module (tests P ⊥ s) :=
  .iInf fun i => .iInf fun _ => (P i).mod

theorem tests_mono (s) {X Y} (h : X ≤ Y) : tests P X s ≤ tests P Y s :=
  iInf_mono fun i => iInf_mono fun _ => (P i).test_mono (h i)

theorem tests_empty (X) : tests P X ∅ = ⊤ := by simp [tests]

theorem tests_insert [DecidableEq ι] (X i s) :
    tests P X (insert i s) = (P i).test (X i) ⊓ tests P X s := by
  apply eq_of_forall_le_iff
  intro Y
  simp [tests,or_imp,forall_and]

theorem le_tests (X s w Y) :
    Y ≤ tests P X s w ↔ ∀ i ∈ s, ((P i).e w).map Y ≤ X i := by
  simp only [tests,iInf_apply,le_iInf_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => (Hom.gc ..).symm

variable {T : S.Sections}

theorem tendsto_image (h : S.Module T) :
    Tendsto (fun w => (A.e w).map (T w)) atTop (𝓝 (A.image T)) := by
  refine tendsto_atTop_iSup ?_
  intro v w hw
  dsimp only
  rw [← A.pre hw,Hom.comp_map]
  exact Hom.map_mono _ (h.one hw)

theorem image_tests_bot (h : S.Module T) (s) (ha : ∀ i ∈ s, A.Separates (P i)) :
    A.image (T ⊓ tests P ⊥ s) = A.image T := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [tests_empty,inf_top_eq]
  | insert i s _ ih =>
    rw [tests_insert, Pi.bot_apply, inf_comm ((P i).test _), ← inf_assoc,
      (ha i (by simp)) _ (h.inf (module_tests_bot P s))]
    exact ih (fun j hj => ha _ (Finset.mem_insert_of_mem hj))

private theorem tendsto_step (h : S.Module T) (s) (ha : ∀ i ∈ s, A.Separates (P i)) (X Y) :
    Tendsto (fun w => gap ((A.e w).map (T w ⊓ tests P X s w)) Y)
      atTop (𝓝 (gap (A.image T) Y)) := by
  have l := A.tendsto_image (h.inf (module_tests_bot P s))
  rw [A.image_tests_bot P h s ha] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (l.gap tendsto_const_nhds) ((A.tendsto_image h).gap tendsto_const_nhds)
    (fun w => gap_mono_left (Hom.map_mono _
      (inf_le_inf le_rfl (tests_mono P s bot_le w))) Y)
    (fun w => gap_mono_left (Hom.map_mono _ inf_le_left) Y)

/-- Cost of simultaneous conditions in the large-width limit. -/
theorem tendsto_tests (h : S.Module T) (s)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i).Separates (P j)) (X) :
    Tendsto (fun w => gap (T w) (tests P X s w)) atTop
      (𝓝 (∑ i ∈ s, gap ((P i).image T) (X i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tests_empty,gap_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, tests_insert]
    have e := ih fun _ h₁ _ h₂ =>
      hp _ (Finset.mem_insert_of_mem h₁) _ (Finset.mem_insert_of_mem h₂)
    have l := (P i).tendsto_step P h s (fun j hj =>
      hp _ (by simp) _ (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)) X (X i)
    refine (l.add e).congr fun w => ?_
    rw [Hom.gap_map,Pi.inf_apply,test,gap_eq,gap_eq,gap_eq,inf_assoc,
      inf_comm (tests P X s w)]
    ring

end Observe
end OAI.NumberTheory.ShaFiniteness.Square
