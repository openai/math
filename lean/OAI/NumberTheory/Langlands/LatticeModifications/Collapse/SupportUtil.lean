module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw

/-!
# Utilities on domination and joint support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits


variable {E X : Type}

namespace Joint

variable {S T : E → X → Prop} {r r' : List E} {x : X} {d : E}

@[simp] theorem nil : Joint S [] x := trivial

@[simp] theorem cons : Joint S (d :: r) x ↔ S d x ∧ Joint S r x := Iff.rfl

theorem iff_forall : Joint S r x ↔ ∀ d ∈ r, S d x := by
  induction r with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem get (h : Joint S r x) (hd : d ∈ r) : S d x := iff_forall.1 h d hd

theorem mono (h : Joint S r x) (mono : S ≤ T) : Joint T r x :=
  iff_forall.2 fun d hd => mono d x (h.get hd)

theorem subset (h : Joint S r x) (le : r' ⊆ r) : Joint S r' x :=
  iff_forall.2 fun _ hd => h.get (le hd)

@[simp] theorem append : Joint S (r ++ r') x ↔ Joint S r x ∧ Joint S r' x := by
  simp only [iff_forall, List.mem_append, or_imp, forall_and]

end Joint

variable [AddCommMonoid E]

namespace Dom

variable {a b c d : E}

@[refl, simp] theorem refl (d : E) : Dom d d := ⟨1, 0, by simp⟩

theorem trans (h : Dom a b) (i : Dom b c) : Dom a c := by
  obtain ⟨n, f, hf⟩ := h
  obtain ⟨m, g, hg⟩ := i
  exact ⟨n * m, f + n • g, by rw [← add_assoc, hf, ← smul_add, hg, mul_smul]⟩

instance : Trans (@Dom E _) Dom Dom := ⟨trans⟩

@[simp] theorem zero (d : E) : Dom 0 d := ⟨0, 0, by simp⟩
theorem left (a b : E) : Dom a (a + b) := ⟨1, b, by simp⟩
theorem right (a b : E) : Dom b (a + b) := add_comm b a ▸ left b a

theorem add_left (h : Dom a c) (i : Dom b c) : Dom (a + b) c := by
  obtain ⟨n, f, hf⟩ := h
  obtain ⟨m, g, hg⟩ := i
  exact ⟨n + m, f + g, by rw [add_add_add_comm, hf, hg, add_smul]⟩

theorem add (h : Dom a b) (i : Dom c d) : Dom (a + c) (b + d) :=
  add_left (h.trans <| left ..) (i.trans <| right ..)

theorem of_mem {r : List E} (ha : a ∈ r) : Dom a r.sum := by
  induction r with
  | nil => cases ha
  | cons _ _ ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact left ..
    · exact (ih ha).trans (right ..)

theorem nsmul (n : ℕ) (a : E) : Dom (n • a) a := ⟨n, 0, add_zero _⟩

theorem of_nsmul (a : E) {n : ℕ} (h : 0 < n) : Dom a (n • a) := by
  cases n with
  | zero => cases h
  | succ n => rw [succ_nsmul]; exact right ..

end Dom

namespace SupportLaw

variable {D : TriCat} {S : E → D → Prop} (h : SupportLaw D S)
include h

theorem stable_joint (r : List E) : D.Stable (Joint S r) := by
  induction r with
  | nil => exact TriCat.stable_true
  | cons d _ ih => exact (h.stable d).and ih

theorem of_joint {d : E} {r : List E} (i : ∃ g ∈ r, Dom g d) : Joint S r ≤ S d := by
  obtain ⟨g, hg, le⟩ := i
  exact fun _ hx => h.mono le _ (hx.get hg)

theorem glue_of_le {r : List E} {d e : E} (le : Joint S r ≤ S (d + e)) :
    D.Glue (Joint S r) (Joint S (d :: r)) (Joint S (e :: r)) := by
  have u : Joint S ((d + e) :: r) = Joint S r :=
    funext fun x => propext ⟨fun hx => hx.2, fun hx => ⟨le x hx, hx⟩⟩
  exact u ▸ h.glue r d e

theorem glue_of_dom {r : List E} {d e : E} (i : ∃ g ∈ r, Dom g (d + e)) :
    D.Glue (Joint S r) (Joint S (d :: r)) (Joint S (e :: r)) :=
  h.glue_of_le (h.of_joint i)

end SupportLaw
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
