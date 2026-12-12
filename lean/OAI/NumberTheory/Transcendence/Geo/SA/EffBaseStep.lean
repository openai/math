module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffBasic
import OAI.NumberTheory.Transcendence.Eff.DNF

/-! # Primitive operations on effective semialgebraic maps

Dispatch the base node by DNF manipulation. To compose graphs, pull out
a finite presentation of the outer formula, so only need to substitute
into variables indexed by `Fin n`.
-/

namespace OAI.NumberTheory.Transcendence.Effective
namespace EffBaseStep

open SACode
open MvPolynomial (X) -- use type variables A B

theorem ident : Can (ECODE A, esa (fun x : A => x)) := by
  eff_intro' A
  eff_unbox
  eff_intro q
  eff_use DNF.litEq (X (.inl q)) (X (.inr ()))
  · eff
  · intro p
    simp only [DNF.eval_litEq, MvPolynomial.eval₂_X]
    rfl


theorem weaken :
    Can (ECODE A B C, SAINPUT f : A → C, esa (fun p : A × B => f p.1)) := by
  eff_intro' A B C f +h
  eff_unbox at h
  eff_unbox
  eff_intro q
  eff_obtain g hg := h q
  · eff
  eff_use g.rename (Sum.map Sum.inl id)
  · eff
  · intro p
    have : eval p ∘ Sum.map Sum.inl id = eval (p.1.1,p.2) := by
      funext i; cases i <;> rfl
    rw [DNF.eval_rename, this, hg]

variable [EffQE]

/-- Substitute functions into formula variables, one slot at a time. -/
theorem replace :
    Can (ECODE A B, SAINPUT f : A → B,
      INPUT (n : ℕ) (q : Fin n → vars B) (d : DNF (Fin n ⊕ vars A)),
        eraw (fun x => d.eval (Sum.elim (eval (f x) ∘ q) (eval x)))) := by
  eff_intro' A B f +hf
  eff_apply can_nat_induction
  · eff_intro q d
    eff_use d.rename (Sum.elim Fin.elim0 id)
    · eff
    · intro x
      rw [DNF.eval_rename]
      have : eval x ∘ Sum.elim Fin.elim0 id = Sum.elim (eval (f x) ∘ q) (eval x) := by
        funext i; rcases i with i|i
        · exact i.elim0
        · rfl
      rw [this]
  · eff_intro n ih q d
    -- Substitute q(0) via its graph.
    eff_unbox at hf
    eff_obtain g hg := hf (q 0)
    · eff
    let r : Fin (n+1) → (Fin n ⊕ vars A) ⊕ Unit := Fin.cases (.inr ()) (Sum.inl ∘ Sum.inl)
    eff_obtain e he := EffQE.elim (Fin n ⊕ vars A)
      ((g.rename (Sum.map Sum.inr id)).conj (d.rename (Sum.elim r (Sum.inl ∘ Sum.inr))))
    · unfold r; eff
    eff_obtain w hw := ih (q ∘ Fin.succ) e
    · eff
    · eff
    eff_use w
    · eff
    · intro x
      let v := Sum.elim (eval (f x) ∘ q ∘ Fin.succ) (eval x)
      have a (y : ℝ) :
          g.eval (Sum.elim v (fun _ => y) ∘ Sum.map Sum.inr id) ↔ eval (f x) (q 0) = y := by
        apply Iff.trans _ (hg (x,y))
        have h : Sum.elim v (fun _ => y) ∘ Sum.map Sum.inr id = eval (x,y) := by
          funext i; cases i <;> rfl
        rw [h]
      have b : Sum.elim v (fun _ => eval (f x) (q 0)) ∘ Sum.elim r (Sum.inl ∘ Sum.inr)
          = Sum.elim (eval (f x) ∘ q) (eval x) := by
        funext i; rcases i with i|i
        · cases i using Fin.cases <;> rfl
        · rfl
      apply (hw x).trans ((he v).trans _)
      simp only [DNF.eval_conj, DNF.eval_rename]
      constructor
      · rintro ⟨y,h,h'⟩
        obtain rfl := (a y).mp h
        rw [← b]; exact h'
      · intro h
        refine ⟨_, (a _).mpr rfl, ?_⟩
        rw [b]
        exact h

theorem pre :
    Can (ECODE A B, SAINPUT f : A → B, ALL p : B → Prop,
      eraw p ⟶ₑ eraw (fun x => p (f x))) := by
  eff_intro' A B f p +k
  eff_obtain g hg := k
  eff_obtain n q e he := DNF.can_finite _ g
  · eff
  eff_obtain w hw := replace A B f n q (e.rename Sum.inl)
  · eff
  · eff
  · eff
  · eff
  eff_use w
  · eff
  · intro x
    apply (hw x).trans (Iff.trans _ (hg (f x)))
    dsimp
    rw [← he, DNF.eval_rename, DNF.eval_rename]
    rfl

theorem compose :
    Can (ECODE A B C, ALL (f : B → C) (g : A → B),
      esa f ⟶ₑ esa g ⟶ₑ esa (fun x => f (g x))) := by
  eff_intro' A B C f g +hf
  eff_unbox at hf
  eff_unbox
  eff_intro q
  eff_apply pre (A × ℝ) (B × ℝ) (fun p => (g p.1, p.2)) (fun p => eval (f p.1) q = p.2)
  · eff_apply esa.pair
    · eff_apply weaken A ℝ B g
      eff
    · eff_apply esa.snd _ A ℝ (fun p => p)
      eff_apply ident
  · eff_apply hf q
    eff


omit [EffQE] in
theorem of_raw :
    Can (ECODE A, ALL p : A → Prop, eraw p ⟶ₑ esa p) := by
  classical
  eff_intro' A p +h
  eff_obtain g hg := h
  eff_unbox
  eff_intro q
  let f : DNF (vars (A × ℝ)) := g.rename Sum.inl
  eff_use (f.conj (DNF.litEq 1 (X (.inr ())))).disj
    (f.neg.conj (DNF.litEq 0 (X (.inr ()))))
  · unfold f; eff
  · intro x
    have hf : f.eval (eval x) ↔ p x.1 := by
      rw [show f = g.rename Sum.inl from rfl, DNF.eval_rename]
      exact hg x.1
    have t : eval x (Sum.inr ()) = x.2 := rfl
    change _ ↔ (if p x.1 then (1 : ℝ) else 0) = x.2
    by_cases hp : p x.1 <;> simp [hf, hp, t]

theorem raw :
    Can (ECODE A, SAINPUT p : A → Prop, eraw p) := by
  classical
  eff_intro' A p
  eff_apply pre A Prop p (fun r => r)
  · eff
  eff_use DNF.litEq (X ()) 1
  · eff
  · intro r
    have t : eval r () = if r then 1 else 0 := rfl
    simp [t]

theorem decide :
    Can (ALL p : Prop, esaC p ⟶ₑ getE p) := by
  eff_intro p h
  eff_obtain g hg := raw Unit (fun _ => p)
  · eff_change esaC p
    eff
  eff_via ∃ l ∈ g, ∀ i ∈ l, i.2 = true ↔
    0 < MvPolynomial.eval₂ (RingHom.id ℤ) (fun _ => 0) i.1
  · eff
  · let k := Int.castRingHom ℝ
    have t (f : MvPolynomial (vars Unit) ℤ) :
        0 < f.eval₂ (RingHom.id ℤ) (fun _ => 0) ↔
        0 < f.eval₂ k (eval ()) := by
      have a : k ∘ (fun _ => 0) = eval () := by funext i; exact nomatch (i : Empty)
      rw [← k.comp_id, ← a, ← MvPolynomial.eval₂_comp_left]
      simp [k]
    apply propext
    apply Iff.trans _ (hg ())
    simp only [t, DNF.eval, k]

public theorem assemblyStep : ESABase where
  comp := compose
  app := esa.app
  pi := esa.pi
  self := ident
  of_raw := of_raw
  raw := raw
  decide := decide
  top := by
    eff_apply of_raw
    eff_use DNF.top
    · eff
    · simp
  conj := by
    eff_intro' A p q
    eff_apply of_raw
    eff_obtain g hg := raw A p
    · eff
    eff_obtain h hh := raw A q
    · eff
    eff_use g.conj h
    · eff
    · simp [hg, hh]
  neg := by
    eff_intro' A p
    eff_apply of_raw
    eff_obtain g hg := raw A p
    · eff
    eff_use g.neg
    · eff
    · simp [hg]
  real_exists := by
    eff_intro' A p
    eff_apply of_raw
    eff_obtain g hg := raw (A × ℝ) (fun z => p z.1 z.2)
    · eff
    eff_obtain e he := EffQE.elim (vars A) g
    · eff
    eff_use e
    · eff
    · intro x
      rw [he]
      exact exists_congr fun y => hg (x,y)
  zero := by
    eff_unbox
    eff_intro q
    eff_use DNF.litEq 0 (X (.inr ()))
    · eff
    · intro x; simp; rfl
  one := by
    eff_unbox
    eff_intro q
    eff_use DNF.litEq 1 (X (.inr ()))
    · eff
    · intro x; simp; rfl
  add := by
    eff_unbox
    eff_intro q
    eff_use DNF.litEq (X (.inl (.inl ())) + X (.inl (.inr ()))) (X (.inr ()))
    · eff
    · intro x; simp; rfl
  mul := by
    eff_unbox
    eff_intro q
    eff_use DNF.litEq (X (.inl (.inl ())) * X (.inl (.inr ()))) (X (.inr ()))
    · eff
    · intro x; simp; rfl
  lt := by
    eff_apply of_raw
    eff_use DNF.lit (X (.inr ()) - X (.inl ())) true
    · eff
    · intro x; simp; rfl

end EffBaseStep
end OAI.NumberTheory.Transcendence.Effective
