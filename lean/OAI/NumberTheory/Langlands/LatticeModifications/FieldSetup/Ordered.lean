module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-! # Closure constraints for ordered clocks -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
  {p : Nat.Primes}

lemma color_eq_variant (t v) : (S.dial t v).color = S.clock.variantColor t v := by
  unfold dial
  dsimp
  split <;> rfl

lemma continuous_color (v) : Continuous fun t => (S.dial t v).color := by
  simp_rw [color_eq_variant]
  exact S.clock.continuous_variantColor _

lemma extra_eq (t i b j) :
    (S.dial t (some (.inr (i,b)))).extra j =
      if i = j then S.clock.extraTime t i b else t (S.clock.onset j) := rfl

lemma continuous_extra (v i) : Continuous fun t => (S.dial t v).extra i := by
  have h := (continuous_apply (S.clock.onset i)).comp (S.continuous_color v)
  rcases v with _|⟨⟨k,b⟩|⟨j,b⟩⟩
  · exact h
  · exact h
  simp_rw [extra_eq]
  split
  · exact S.clock.continuous_extraTime ..
  · exact h

variable {S} {a : S.QuakeShape} {s : Bool} {t : S.clock.Color}

lemma Ordered.extra (ht : Ordered p a s t) (v i) :
    (S.dial t v).color (S.clock.onset i) ≤ (S.dial t v).extra i := by
  rcases v with _|⟨⟨k,b⟩|⟨j,b⟩⟩
  · exact le_rfl
  · exact le_rfl
  rw [extra_eq]
  split
  · subst j
    have hi : 0 < S.clock.slack t (S.clock.onset i) := by
      cases i
      · exact ht.1.basic.slack_pos (by exact Nat.zero_lt_succ _) (by exact Nat.le_add_right 3 2)
      · exact ht.1.basic.aux_slack_pos ..
    obtain ⟨h,h',_⟩ := ClockData.extraTime_chain hi
    cases b
    · exact h.le
    · exact (h.trans h').le
  · exact le_rfl

lemma Ordered.variant (ht : Ordered p a s t) (v) :
    Ordered p a s (S.dial t v).color := by
  rw [color_eq_variant]
  exact ⟨ht.1.variantColor _,ht.2.variantColor _⟩

lemma sorted_closure (l : S.Scope p) (ht : t ∈ closure {t | Ordered p a s t}) (v) :
    (S.dial t v).Sorted p a s := by
  have cont j : Continuous fun t => (S.dial t v).color j :=
    (continuous_apply j).comp (S.continuous_color v)
  have le {f g : S.clock.Color → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ x, Ordered p a s x → f x ≤ g x) : f t ≤ g t :=
    closure_minimal (fun x => h x) (isClosed_le hf hg) ht
  have two {i j}
      (h : ∀ x, Ordered p a s x → x i ≤ x j) :
      (S.dial t v).color i ≤ (S.dial t v).color j :=
    le (cont _) (cont _) (fun _ hx => h _ (hx.variant v))
  have two' {i j}
      (h : ∀ x, Ordered p a s x → x i ≤ x j + logP p) :
      (S.dial t v).color i ≤ (S.dial t v).color j + logP p :=
    le (cont _) ((cont _).add continuous_const) (fun _ hx => h _ (hx.variant v))
  have mono (i) (j k) (h : j < k) :
      (S.dial t v).color ⟨i,j⟩ ≤ (S.dial t v).color ⟨i,k⟩ :=
    two (fun _ hx => (hx.1.basic.mono i h).le)
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun i => mono _ _ _ (show 1 < (3 : Fin 5) by decide)
  · exact List.pairwise_iff_get.mpr fun i j h => two fun _ hx =>
      (List.pairwise_iff_get.mp hx.1.pairwise i j h _ _).le
  · exact fun _ _ => two' fun _ hx => sub_le_iff_le_add'.mp (hx.2 _ _ _ _).le
  · intro i
    refine ⟨mono _ _ _ (show 0 < (1 : Fin 2) by decide), two' fun _ hx => ?_⟩
    exact sub_le_iff_le_add'.mp ((hx.1.basic.aux i).le.trans l.cap_ok)
  · exact fun _ => mono _ _ _ (show 1 < (2 : Fin 5) by decide)
  · exact fun i _ => le (cont _) (S.continuous_extra ..) (fun _ hx => hx.extra v i)

lemma Ordered.ready (l : S.Scope p) (ht : Ordered p a s t) (v) :
    Cursor.Ready (a.arr s) p (S.dial t v) :=
  (sorted_closure l (subset_closure ht) v).toReady

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
