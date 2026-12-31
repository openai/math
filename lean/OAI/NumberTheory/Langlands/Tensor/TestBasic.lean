module

public import OAI.NumberTheory.Langlands.Tensor.Price
public import OAI.NumberTheory.Langlands.Tensor.Format.Legs
public import Mathlib.Basic.Finite.Prod

/-!
# Equality of tests
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β γ : Type} [Zero K]

namespace Test

theorem mk_equiv [Finite α] [Finite β]
    {A : Format X α} {t : α → K} {B : Format X β} {u : β → K}
    (e : α ≃ β) (fmt : ∀ x a a', B.eqAt x (e a) (e a') ↔ A.eqAt x a a')
    (coeff : ∀ a, u (e a) = t a) :
    Test.mk A t = Test.mk B u :=
  pad e ⟨fmt, coeff, fun b h => (h (e.surjective b)).elim⟩

/-- Matching by a relation that covers all nonzero entries. -/
structure Match (A : Format X α) (t : α → K) (B : Format X β) (u : β → K)
    (R : α → β → Prop) : Prop where
  left : ∀ a, t a ≠ 0 → ∃ b, R a b
  right : ∀ b, u b ≠ 0 → ∃ a, R a b
  fmt : ∀ ⦃a b a' b'⦄, R a b → R a' b' →
    ∀ x, A.eqAt x a a' ↔ B.eqAt x b b'
  coeff : ∀ ⦃a b⦄, R a b → t a = u b

variable {A : Format X α} {t : α → K} {B : Format X β} {u : β → K} {R : α → β → Prop}

theorem Match.symm (h : Match A t B u R) : Match B u A t (fun b a => R a b) :=
  ⟨h.right, h.left, fun _ _ _ _ r s x => (h.fmt r s x).symm,
   fun _ _ r => (h.coeff r).symm⟩

theorem Match.left_unique (h : Match A t B u R) {a a' b}
    (r : R a b) (s : R a' b) : a = a' :=
  A.sep fun x => (h.fmt r s x).mpr (B.eqAt_refl ..)

theorem Match.right_unique (h : Match A t B u R) {a b b'}
    (r : R a b) (s : R a b') : b = b' :=
  h.symm.left_unique r s

theorem Match.pads {f} (h : Pads A t B u f) : Match A t B u (fun a b => f a = b) :=
  ⟨fun _ _ => ⟨_, rfl⟩, fun _ hb =>
    Classical.byContradiction fun h' => hb (h.zero _ h'),
   by rintro a _ a' _ rfl rfl x; exact (h.fmt ..).symm,
   by rintro a _ rfl; exact (h.coeff a).symm⟩

theorem Match.trans (h : Match A t B u R)
    {C : Format X γ} {v : γ → K} {S} (k : Match B u C v S) :
    Match A t C v (fun a c => ∃ b, R a b ∧ S b c) := by
  constructor
  · intro a ha
    obtain ⟨b,r⟩ := h.left a ha
    obtain ⟨c,s⟩ := k.left b ((h.coeff r) ▸ ha)
    exact ⟨c,b,r,s⟩
  · intro c hc
    obtain ⟨b,s⟩ := k.right c hc
    obtain ⟨a,r⟩ := h.right b ((k.coeff s) ▸ hc)
    exact ⟨a,b,r,s⟩
  · rintro a c d f ⟨b,r,s⟩ ⟨e,v,w⟩ x
    exact (h.fmt r v x).trans (k.fmt s w x)
  · rintro a c ⟨b,r,s⟩
    exact (h.coeff r).trans (k.coeff s)

variable [Finite α] [Finite β]

theorem Match.eq (h : Match A t B u R) : Test.mk A t = Test.mk B u := by
  let i : {p : α × β // R p.1 p.2} ↪ α :=
    ⟨fun p => p.val.1, by
      rintro ⟨⟨a,b⟩,r⟩ ⟨⟨a',b'⟩,s⟩ (e : a = a')
      subst a'
      cases h.right_unique r s
      rfl⟩
  trans Test.mk (A.pull i) (t ∘ i)
  · symm
    refine pad i ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, ?_⟩
    intro a ha
    by_contra ht
    obtain ⟨b,r⟩ := h.left a ht
    exact ha ⟨⟨⟨a,b⟩,r⟩, rfl⟩
  · refine pad (fun p => p.val.2)
      ⟨fun x p q => (h.fmt p.property q.property x).symm,
       fun p => (h.coeff p.property).symm, ?_⟩
    intro b hb
    by_contra hu
    obtain ⟨a,r⟩ := h.right b hu
    exact hb ⟨⟨⟨a,b⟩,r⟩, rfl⟩

theorem mk_eq_iff : Test.mk A t = Test.mk B u ↔ ∃ R, Match A t B u R := by
  let P : Test X K → Prop := lift (fun C v => ∃ R, Match A t C v R) <| by
    intro _ _ _ _ _ _ _ _ _ h
    apply propext
    exact ⟨fun ⟨_, k⟩ => ⟨_, k.trans (.pads h)⟩, fun ⟨_, k⟩ => ⟨_, k.trans (.symm (.pads h))⟩⟩
  refine ⟨fun e => ?_, fun ⟨_, h⟩ => h.eq⟩
  have r : P (Test.mk B u) := by
    rw [← e]
    simp only [P, lift_mk]
    exact ⟨_, .pads (f := id)
      ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ h => (h ⟨_, rfl⟩).elim⟩⟩
  simpa only [P, lift_mk] using r

instance : Zero (Test X K) := ⟨Test.mk (α := Empty) .triv 0⟩

theorem mk_zero (A : Format X α) : Test.mk A (0 : α → K) = 0 :=
  Eq.symm (pad Empty.elim ⟨fun _ a => a.elim, fun _ => rfl, fun _ _ => rfl⟩)

@[simp] theorem mk_eq_zero : Test.mk A t = 0 ↔ t = 0 := by
  rw [show (0 : Test X K) = Test.mk A 0 from (mk_zero _).symm]
  refine ⟨fun e => ?_, fun h => congrArg _ h⟩
  obtain ⟨R,h⟩ := mk_eq_iff.mp e
  funext a
  by_contra hne
  obtain ⟨_,r⟩ := h.left a hne
  exact hne (show t a = 0 from h.coeff r)

end Test

/-- Place in a larger array by rows, filling with zero. -/
def pad (f : α → β) (t : α → K) : β → K :=
  Function.extend f t 0

theorem pad_apply {f : α → β} (hf : Function.Injective f) (t : α → K) (a) :
    pad f t (f a) = t a :=
  hf.extend_apply t _ a

theorem pad_zero {f : α → β} (t : α → K) {b} (h : b ∉ Set.range f) : pad f t b = 0 :=
  Function.extend_apply' t _ b h

theorem Pads.pad {A : Format X α} {B : Format X β} (t : α → K) (f : α → β)
    (h : ∀ x a b, B.eqAt x (f a) (f b) ↔ A.eqAt x a b) :
    Pads A t B (pad f t) f :=
  ⟨h, pad_apply (f := f) (fun _ _ e => A.sep (fun x => (h ..).mp (e ▸ B.eqAt_refl x _))) _,
    fun _ => pad_zero t⟩

theorem Test.ind_legs [Finite X] {motive : Test X K → Prop}
    (h : ∀ {α : X → Type} [∀ x, Finite (α x)] (t : (∀ x, α x) → K),
      motive (Test.mk (Format.legs id) t)) : ∀ t, motive t := by
  apply Test.ind
  intro _ _ A t
  rw [Test.pad _ (Pads.pad t _ (A.code_fmt id (fun x _ => ⟨x,rfl⟩)))]
  apply h

end OAI.NumberTheory.Langlands.Tensor
