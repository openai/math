module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-! # H⁰ detects path-connectedness -/

public section

namespace OAI.NumberTheory.Transcendence.Betti

variable {A X Y : Type} [AddCommGroup A] [Nontrivial A]
  [TopologicalSpace X] [TopologicalSpace Y]

lemma joined_iff_eq_value (x y : X) :
    Joined x y ↔ ∀ c : cohom A X 0, value x c = value y c := by
  classical
  refine ⟨fun h c => value_joined c h, fun h => ?_⟩
  obtain ⟨a,ha⟩ := exists_ne (0 : A)
  obtain ⟨c,hc⟩ := exists_value (fun z => if Joined x z then a else 0) (fun z w h => by
    rw [show Joined x z ↔ Joined x w from ⟨(·.trans h), (·.trans h.symm)⟩])
  by_contra hn
  exact ha (by simpa [hc, Joined.refl, hn] using h c)

lemma constClass_bijective_iff :
    Function.Bijective (constClass (A := A) X) ↔ PathConnectedSpace X := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun _ => constClass_bijective⟩
  · by_contra hn
    obtain ⟨a,b,hne⟩ := exists_pair_ne A
    exact hne (h.1 (value_ext (fun x => (hn ⟨x⟩).elim)))
  · intro x y
    rw [joined_iff_eq_value (A := A)]
    intro c
    obtain ⟨a,rfl⟩ := h.2 c
    rw [value_constClass, value_constClass]

lemma pathConnectedSpace_iff_of_bijective_pull (f : C(X, Y))
    (h : Function.Bijective ((pull A f).H 0)) :
    PathConnectedSpace X ↔ PathConnectedSpace Y := by
  have e : ⇑(constClass (A := A) X) = ⇑((pull A f).H 0) ∘ (constClass Y) :=
    funext fun a => (pull_constClass f a).symm
  rw [← constClass_bijective_iff (A := A), ← constClass_bijective_iff (A := A), e]
  exact h.of_comp_iff' _

end OAI.NumberTheory.Transcendence.Betti
