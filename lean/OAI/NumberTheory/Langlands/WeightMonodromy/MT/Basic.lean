module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank
public import OAI.NumberTheory.Langlands.EN.LowAll
import OAI.NumberTheory.Langlands.EN.CapBasic

/-! Elementary meter calculations on one error/reading. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Lab

variable {G : Geo finiteKit} {X Y : L} {A C : AL}

section Error

variable (r : Em G A) (x : State G X)

private lemma step (g : Gate X X) (x y : State G X) :
    displacement g x ≤ 2 * dist x y + displacement g y := by
  have h := dist_triangle4 (push g x) (push g y) y x
  rw [dist_push, dist_comm y x, add_right_comm, ← two_mul] at h
  exact h

lemma miss_le (y : State G X) (f : X → A) :
    miss r x f ≤ 2 * dist x y + miss r y f := by
  rw [← dist_tens_tens_right x y r.state]
  exact step ..

lemma miss_le_right (q : Em G A) (f : X → A) :
    miss r x f ≤ 2 * dist r q + miss q x f := by
  change _ ≤ 2 * dist r.state q.state + _
  rw [← dist_tens_tens_left x]
  exact step ..

lemma miss_push (e : Gate X Y) (f : Y → A) :
    miss r (push e x) f = miss r x (f ∘ e) := by
  symm
  unfold miss disp
  exact ((carries (rfl : push e x = _)).prod (Carries.refl r.state)).displacement_eq
    fun _ => rfl

lemma miss_tens_snd (y : State G Y) (f : Y → A) :
    miss r (x ⊗ₑ y) (fun a => f a.2) = miss r y f := by
  unfold miss disp
  rw [← displacement_refl_prod (x := x) (y := y ⊗ₑ r.state)]
  exact (Carries.assoc x y _).displacement_eq fun _ => rfl

lemma miss_tens_fst (y : State G Y) (f : X → A) :
    miss r (x ⊗ₑ y) (fun a => f a.1) = miss r x f := by
  rw [← push_swap y x, miss_push]
  exact miss_tens_snd ..

lemma miss_add (f g : X → A) :
    miss r x (fun a => f a + g a) ≤ miss r x f + miss r x g := by
  have he : shear A (⟨fun a => f a + g a, True.intro⟩ : Map X A.lab) =
      (shear A ⟨f,True.intro⟩).trans (shear A ⟨g,True.intro⟩) :=
    Gate.ext fun a => Prod.ext rfl (add_assoc (a.2 : A) _ _).symm
  unfold miss disp
  rw [he]
  exact displacement_trans_le ..

lemma miss_neg (f : X → A) :
    miss r x (fun a => - f a) = miss r x f := by
  have he : shear A (⟨fun a => - f a, True.intro⟩ : Map X A.lab) =
      (shear A ⟨f,True.intro⟩).symm :=
    Gate.ext fun _ => rfl
  unfold miss disp
  rw [he, displacement_symm]

end Error

namespace Sees

variable {r : Em G A} {x : State G X} {f g : X → A}

lemma self (r : Em G A) : Sees r r.state id := r.emits

lemma emit (h : Sees r x f) : Emit A ⟨f,True.intro⟩ x r.state := h

lemma zero (h : Sees r x f) : miss r x f = 0 := sees_iff.mp h

lemma mono (h : Sees r x f) {q} (e : q ≤ r) : Sees q x f :=
  h.emit.trans_id e

lemma comp (h : Sees r x f) {t : Em G C} (e : A →+ C)
    (he : Sees t r.state e) :
    Sees t x (fun a => e (f a)) :=
  h.emit.trans (g := (⟨e,True.intro⟩ : A.Hom C)) he

lemma fst (h : Sees r x f) (y : State G Y) :
    Sees r (x ⊗ₑ y) (fun a => f a.1) := by
  rw [sees_iff, miss_tens_fst, h.zero]

lemma snd (h : Sees r x f) (y : State G Y) :
    Sees r (y ⊗ₑ x) (fun a => f a.2) := by
  rw [sees_iff, miss_tens_snd, h.zero]

lemma add (h : Sees r x f) (k : Sees r x g) :
    Sees r x (fun a => f a + g a) := by
  have he := miss_add r x f g
  rw [h.zero,k.zero,add_zero] at he
  exact sees_iff.mpr (le_antisymm he (miss_nonneg ..))

lemma neg (h : Sees r x f) :
    Sees r x (fun a => - f a) := by
  rw [sees_iff,miss_neg,h.zero]

lemma sub (h : Sees r x f) (k : Sees r x g) :
    Sees r x (fun a => f a - g a) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma const (r : Em G A) (x : State G X) (a : A) : Sees r x (fun _ => a) := by
  obtain ⟨_,b,hb⟩ := r.capped
  let y := anchor G A.lab b
  have h : Sees (Em.c G A b) y (fun _ => a) := emit_anchor G A _ le_rfl
  rw [sees_iff, ← miss_tens_fst r x y]
  exact ((h.mono (q := r) hb.high).snd x).zero

end Sees

lemma sees_low {x : State G X} {b} (h : LowAll x b) (A : AL) (f : X → A) :
    Sees (Em.c G A b) x f := h A ⟨f,True.intro⟩

lemma cap_anchor_zero (G : Geo finiteKit) (A : AL) (δ : ℝ) :
    cap δ (Em.c G A 0) = 0 := by simp [cap,cost]

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
