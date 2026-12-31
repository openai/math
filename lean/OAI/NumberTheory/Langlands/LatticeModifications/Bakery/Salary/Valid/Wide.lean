module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary

/-!
# Width margins via color rays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Wall Lab

namespace Salary

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}

namespace Valid

variable {a : Salary s v Q} (h : a.Valid)
include h

lemma wide_here {x} (hx : s.F.White x) :
    a.orchard.wide (a.price.pigment (s.here x)) := by
  rw [← h.align]
  exact (h.whole.extensive x hx).wide

lemma wide_single (c : s.F) :
    a.orchard.wide (a.price.pigment (Pi.single c 1)) := by
  let x : Qty := Pi.single c.val 1
  have e : s.here x = Pi.single c 1 := by
    funext j
    by_cases hj : j = c
    · subst j
      simp [Station.here,x]
    · have : j.val ≠ c.val := fun h => hj (Subtype.ext h)
      simp [Station.here,x,this,hj]
  rw [← e]
  apply h.wide_here
  refine ⟨fun i hi => Pi.single_eq_of_ne (fun hij : i = c.val => hi (hij ▸ c.property)) _, ?_, ?_⟩
  · intro i; simp [x, Pi.single_apply]; split <;> norm_num
  · rcases c with ⟨⟨i,k⟩, hc⟩
    intro r hr
    have hi : i ∈ s.F.slots := Finset.mem_image.mpr ⟨_, hc, rfl⟩
    obtain ⟨j, hj⟩ := h.one
    rw [hj, Finset.mem_singleton] at hi hr
    have : r = i := hr.trans hi.symm
    rw [this]
    exact ⟨k, by simp [x]⟩

lemma wide_mono {u v} (p : a.orchard.wide (a.price.pigment u)) (i : u ≤ v) :
    a.orchard.wide (a.price.pigment v) := by
  let t (c : s.F) := (v-u) c
  have e : ∑ c, t c • (Pi.single c 1 : s.F → ℝ) = v-u := by
    funext j
    simp [Pi.single_apply, t]
  have f (S : Finset s.F) : a.orchard.wide
      (a.price.pigment ((∑ c ∈ S, t c • Pi.single c 1) + u)) := by
    induction S using Finset.induction_on with
    | empty => rwa [Finset.sum_empty, zero_add]
    | @insert c S hc ih =>
      rw [Finset.sum_insert hc, add_assoc]
      have : 0 ≤ t c := sub_nonneg.mpr (i c)
      rcases this.eq_or_lt with z | z
      · rwa [← z, zero_smul, zero_add]
      rw [map_add, map_smul]
      exact h.ready.sound.wide_add (h.ready.sound.wide_smul (h.wide_single c) z) ih
  specialize f Finset.univ
  rwa [e, sub_add_cancel] at f

end Valid

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
