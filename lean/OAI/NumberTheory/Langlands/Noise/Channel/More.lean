module

public import OAI.NumberTheory.Langlands.Noise.Channel
import OAI.NumberTheory.Langlands.Noise.Pad
import OAI.NumberTheory.Langlands.EN.ReadLine

/-!
# Consequences of channel laws
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Channel

open EN Lab FinLaw

variable [Channels] {G : Geo finiteKit} (hG : Physical G)
  {α β γ δ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]

lemma height {V : Type} (W : World finiteKit V) [GoodWorld W]
    (hW : Physical W.gen) (C : Channel α β) :
    W.height (C.state W.gen) = 0 :=
  (laws hW).stable (stable_height W) C

include hG

/-- Transport criterion, pointwise version. -/
lemma transport (C : Channel α β) (D : Channel γ δ)
    (e : Gate (ofFinite α) (ofFinite γ)) (f : β ≃ δ)
    (h : ∀ x y, D (e x) (f y) = C x y) :
    push e (C.state G) = D.state G := by
  have : D = C.relabel e.toEquiv f := by
    ext x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := f.surjective y
    rw [h, relabel_apply, map_equiv_apply, f.symm_apply_apply]
    rw [show e.toEquiv.symm (e x) = x from e.symm_apply_apply x]
  rw [this, (laws hG).relabel]

lemma state_noiseless :
    (noiseless (α := α)).state G = anchor G (ofFinite α) 1 := by
  change (det (.all (ofFinite α))).state G = _
  rw [(laws hG).det, tag_all]

lemma state_blank : (blank (α := α) (β := β)).state G = 0 := by
  let p : Piece (ofFinite α) (ofFinite Unit) := .empty _
  let B : Channel Unit β := blank
  have hb : B.state G = 0 := by
    let : Subsingleton (State G (ofFinite Unit)) :=
      inferInstanceAs (Subsingleton (State G finiteKit.unit))
    exact Subsingleton.elim ..
  rw [← transport hG ((det p).prod B) blank (.prodUnit (ofFinite α)) (Equiv.punitProd β)]
  · rw [(laws hG).prod, (laws hG).det, hb]
    exact (push_prodUnit _).trans (tag_empty ..)
  · rintro x ⟨⟨⟩,y⟩
    rw [prod_apply, FinLaw.prod_apply, det_apply, single_apply, ite_eq_left rfl, one_mul]
    rfl

lemma state_pad (C : Channel α β) (B : Lab finiteKit)
    (e : Gate ((ofFinite α).prod B) ((ofFinite α).prod B))
    (he : ∀ x, (e x).1 = x.1) :
    push e (C.state G ⊗ₑ 0) = C.state G ⊗ₑ 0 := by
  let D := C.prod (blank : Channel B Unit)
  have hs : D.state G = C.state G ⊗ₑ (0 : State G B) :=
    ((laws hG).prod _ _).trans (by rw [state_blank hG]; rfl)
  have t := transport hG D D e (Equiv.refl _) (by
    intro x y
    change C (e x).1 y.1 * (unif Unit) y.2 = C x.1 y.1 * (unif Unit) y.2
    rw [he])
  rwa [hs] at t

lemma low (C : Channel α β) (B : ALab finiteKit) (f : Map (ofFinite α) B.lab) :
    Low B f (C.state G) 0 := by
  rw [Low, anchor_zero]
  exact state_pad hG C B.lab (shear B f) (fun _ => rfl)

lemma high (C : Channel α β) (B : ALab finiteKit)
    (s : Shift (ofFinite α) B) (t : Shift (ofFinite β) B)
    (h : ∀ i x y, C (s x i) (t y i) = C x y) :
    High s (C.state G) 1 := by
  let D := (noiseless (α := B)).prod C
  have q := transport hG D D s.gate t.gate.toEquiv (by
    classical
    rintro ⟨i,x⟩ ⟨j,y⟩
    change single i j * C (s x i) (t y j) = single i j * C x y
    rw [single_apply]
    split
    · subst j; rw [h]
    · simp)
  rwa [(laws hG).prod, state_noiseless hG] at q

variable {A : Type} [AddCommGroup A] [Finite A]

lemma caps (p : FinLaw A) : Caps (.ofFinite A) ((additive p).state G) 0 1 := by
  refine ⟨zero_le_one, low hG (additive p) _ _, high hG (additive p) _ _ (.reg (.ofFinite A)) ?_⟩
  intro i x y
  rw [additive_mass, additive_mass]
  exact congrArg (p ·) (add_sub_add_right_eq_sub y x i)

lemma even (p : FinLaw A) (he : ∀ x, p (-x) = p x) :
    IsEven (.ofFinite A) ((additive p).state G) := by
  refine transport hG (additive p) _ (negGate (.ofFinite A)) (Equiv.neg A) ?_
  intro x y
  rw [additive_mass, additive_mass]
  change p (-y - -x) = _
  rw [show -y - -x = -(y-x) by abel, he]

end OAI.NumberTheory.Langlands.Noise.Channel
