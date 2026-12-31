module

public import Mathlib.Logic.Relator
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Choose

/-! Matching through a bijective change of index set. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open Relator

section
variable {A B : Type*} {X : A → Type*} {Y : B → Type*}

theorem onto {e : A → B} (h : Function.Bijective e) (x : ∀ a, Y (e a)) :
    ∃ y : ∀ b, Y b, ∀ a, y (e a) = x a := by
  choose g hg using h.2
  let y b := (hg b) ▸ x (g b)
  refine ⟨y, fun a => ?_⟩
  suffices ∀ a' (p : e a' = e a), p ▸ x a' = x a from this _ (hg _)
  intro a' p
  cases h.1 p
  rfl

theorem bi_pi {e : A → B} (h : Function.Bijective e)
    {R : ∀ a, X a → Y (e a) → Prop} (k : ∀ a, BiTotal (R a)) :
    BiTotal (fun (x : ∀ a, X a) (y : ∀ b, Y b) => ∀ a, R a (x a) (y (e a))) := by
  constructor
  · intro x
    choose y hy using fun a => (k a).1 (x a)
    obtain ⟨z,hz⟩ := onto h y
    exact ⟨z,fun a => by rw [hz]; exact hy a⟩
  · intro y
    choose x hx using fun a => (k a).2 (y (e a))
    exact ⟨x,hx⟩


theorem bi_pi' {e : B → A} (h : Function.Bijective e)
    {R : ∀ b, X (e b) → Y b → Prop} (k : ∀ b, BiTotal (R b)) :
    BiTotal (fun (x : ∀ a, X a) (y : ∀ b, Y b) => ∀ b, R b (x (e b)) (y b)) :=
  (bi_pi h (R := fun b y x => R b x y) fun b => ⟨(k b).2, (k b).1⟩).symm (fun _ _ p => p)

theorem bi_iff : BiTotal Iff :=
  ⟨fun p => ⟨p,Iff.rfl⟩, fun p => ⟨p,Iff.rfl⟩⟩
end

variable {A B : Sort*} {P : A → Prop} {Q : B → Prop}

lemma all_of {f : A → B} (h : Function.Surjective f) (k : ∀ a, P a ↔ Q (f a)) :
    (∀ a, P a) ↔ ∀ b, Q b :=
  (forall_congr' k).trans h.forall.symm

lemma all'_of {f : B → A} (h : Function.Surjective f) (k : ∀ b, P (f b) ↔ Q b) :
    (∀ a, P a) ↔ ∀ b, Q b :=
  h.forall.trans (forall_congr' k)

lemma ex_of {f : A → B} (h : Function.Surjective f) (k : ∀ a, P a ↔ Q (f a)) :
    (∃ a, P a) ↔ ∃ b, Q b :=
  (exists_congr k).trans h.exists.symm

lemma ex'_of {f : B → A} (h : Function.Surjective f) (k : ∀ b, P (f b) ↔ Q b) :
    (∃ a, P a) ↔ ∃ b, Q b :=
  h.exists.trans (exists_congr k)

lemma ex_proof {A B : Prop} {P : A → Prop} {Q : B → Prop}
    (h : A ↔ B) (k : ∀ a b, P a ↔ Q b) : (∃ a, P a) ↔ ∃ b, Q b :=
  ⟨fun ⟨a,p⟩ => ⟨h.mp a, (k ..).mp p⟩, fun ⟨b,q⟩ => ⟨h.mpr b,(k ..).mpr q⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
