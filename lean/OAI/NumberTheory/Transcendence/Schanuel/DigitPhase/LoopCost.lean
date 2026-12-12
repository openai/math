module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith

/-! # A subadditive estimate on permutation actions

Catalytic identity to assist passing from a translation symmetry of a state to
other controlled changes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open Equiv
open scoped Alphabet

variable {J S : Type} [AddCommGroup J]

/-- A subadditive isometry-invariant cost on controlled permutations of
dyadic alphabets. -/
structure LoopCost (X : Type) where
  bill {Y : Type} [Alphabet Y] (f : X → Perm Y) : ℝ
  free {Y} [Alphabet Y] (g : Perm Y) : bill (fun _ => g) ≤ 0
  mul_le {Y} [Alphabet Y] (f g : X → Perm Y) : bill (f * g) ≤ bill f + bill g
  inv_le {Y} [Alphabet Y] (f : X → Perm Y) : bill (f⁻¹) ≤ bill f
  pad {Y Z V : Type} [Alphabet Y] [Alphabet Z] [Alphabet V] (f : X → Perm Y)
    (g : X → Perm V) (e : V ≃ (Y × Z)) (h : ∀ x v,
      e (g x v) = prodCongr (f x) (Equiv.refl Z) (e v)) :
    bill g = bill f

namespace LoopCost

variable [Alphabet J] [Alphabet S] {X : Type} (p : LoopCost X)

private def table (τ : J → Perm S) (j : J) : Perm (J → S) :=
  piCongrRight fun i => τ (j - i)

-- Rotate the table by acting on an extra J-register.
private theorem table_cost (τ : J → Perm S) (j : X → J) :
    p.bill (fun x => table τ (j x)) ≤ 2 * p.bill (fun x => Equiv.addRight (j x)) := by
  let lift : X → Perm (J × (J → S)) := fun x =>
    prodCongr (Equiv.addRight (j x)) (Equiv.refl _)
  let b : X → Perm (J × (J → S)) := fun _ => prodCongrRight (table τ)
  have h : p.bill (lift⁻¹ * b * lift) ≤ 2 * p.bill lift := by
    have : p.bill b ≤ 0 := p.free _
    linarith [p.mul_le (lift⁻¹ * b) lift, p.mul_le lift⁻¹ b, p.inv_le lift]
  have hlift : p.bill lift = p.bill (fun x => Equiv.addRight (j x)) :=
    p.pad _ _ (Equiv.refl (J × (J → S))) (by intros; rfl)
  rw [hlift] at h
  refine Eq.trans_le ?_ h
  symm
  refine p.pad _ _
    ((prodCongrRight fun k => arrowCongr (Equiv.addLeft k).symm (Equiv.refl _)).trans
      (prodComm _ _)) ?_
  rintro x ⟨k,a⟩
  ext i
  all_goals simp [lift, b, table]

-- Its commutator with a fixed action in the front slot isolates that slot.
private theorem comm_cost (τ : J → Perm S) (b : Perm S) (j : X → J) :
    p.bill (fun x => τ (j x) * b * (τ (j x))⁻¹ * b⁻¹) ≤
      4 * p.bill (fun x => Equiv.addRight (j x)) := by
  classical
  let A : X → Perm (J → S) := fun x => table τ (j x)
  let B : X → Perm (J → S) := fun _ => piCongrRight (fun i => if i = 0 then b else 1)
  have h : p.bill (A * B * A⁻¹ * B⁻¹) ≤ _ := p.mul_le _ _
  have ha : p.bill A ≤ _ := p.table_cost τ j
  have hb : p.bill B ≤ 0 := p.free _
  have goal : p.bill (A * B * A⁻¹ * B⁻¹) ≤
      4 * p.bill (fun x => Equiv.addRight (j x)) := by
    linarith [p.mul_le (A * B) A⁻¹, p.mul_le A B, p.inv_le A, p.inv_le B]
  refine Eq.trans_le ?_ goal
  symm
  refine p.pad _ _ (piSplitAt 0 _) ?_
  intro x f
  ext i
  · simp [A, B, table]
  · simp [A, B, table, i.prop]
    rfl

/-- To apply an involution depending on `j` it costs at most four translations. -/
theorem read_inv (σ : J → Perm S) (hs : ∀ i, (σ i)⁻¹ = σ i) (j : X → J) :
    p.bill (fun x => σ (j x)) ≤ 4 * p.bill (fun x => Equiv.addRight (j x)) := by
  let τ : J → Perm (Bool × S) := fun i => prodCongrRight (fun b => if b then σ i else 1)
  let b : Perm (Bool × S) := prodCongr (swap true false) 1
  refine Eq.trans_le ?_ (p.comm_cost τ b j)
  symm
  refine p.pad _ _ (prodComm Bool S) ?_
  rintro x ⟨(_|_),s⟩ <;> simp [τ,b]
  · exact DFunLike.congr_fun (hs _) _
  · rfl

-- Factor a permutation as two involutions by reflecting its orbits.
private theorem factor {T : Type} (g : Perm T) :
    ∃ a b : Perm T, a * b = g ∧ a⁻¹ = a ∧ b⁻¹ = b := by
  have H (x : T) : ∃ o, g.SameCycle x o := ⟨_, .refl _ _⟩
  let o x := Classical.choose (H x)
  have ho x : g.SameCycle x (o x) := Classical.choose_spec (H x)
  have osc {x y} (h : g.SameCycle x y) : o x = o y := by
    have : g.SameCycle x = g.SameCycle y := by
      ext
      exact ⟨h.symm.trans, h.trans⟩
    unfold o
    congr
  choose n hn using show ∀ x, ∃ n : ℤ, (g ^ n) (o x) = x from fun x => (ho x).symm
  let r (a : ℤ) x := (g ^ (a - n x)) (o x)
  have hi a : Function.Involutive (r a) := by
    intro x
    have oe : o (r a x) = o x :=
      (osc ((ho x).trans ⟨a - n x, rfl⟩)).symm
    apply (g ^ (n (r a x) - n x)).injective
    change (g ^ _) ((g ^ (a - n (r a x))) (o (r a x))) = _
    rw [← Perm.mul_apply, ← zpow_add, show _ + (a - n (r a x)) = a - n x by omega, oe]
    conv_rhs => arg 2; rw [← hn x]
    conv_rhs => rw [← Perm.mul_apply, ← zpow_add, sub_add_cancel, ← oe, hn]
  have r1 x : r 1 x = g (r 0 x) := by
    unfold r
    rw [show 1 - n x = 1 + (0 - n x) by omega, zpow_add, zpow_one, Perm.mul_apply]
  refine ⟨(hi 1).toPerm _, (hi 0).toPerm _, ?_, rfl, rfl⟩
  ext x
  change r 1 (r 0 x) = _
  rw [r1, hi 0 x]

theorem read_bill (σ : J → Perm S) (j : X → J) :
    p.bill (fun x => σ (j x)) ≤ 8 * p.bill (fun x => Equiv.addRight (j x)) := by
  choose a b hab ha hb using fun i => factor (σ i)
  rw [show (fun x => σ (j x)) = (fun x => a (j x)) * fun x => b (j x) from
    funext (fun x => (hab _).symm)]
  refine (p.mul_le _ _).trans ?_
  linarith [p.read_inv a ha j, p.read_inv b hb j]

end LoopCost
end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase
