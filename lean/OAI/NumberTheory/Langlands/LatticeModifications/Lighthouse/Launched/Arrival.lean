module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Fairway
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Bond

/-! Deliver populated brackets. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

open Peak Rees _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {R : Roster} {B : Wall.Shape R} {x y : Pod B M}

variable {v : Council B M} {T : Clerk.Scope Ω} {Q : Ministry.Floor v.st h e}
  {f : Feather s v.st.F} {θ : e.O.Prices v.m.Q}
  {i : Sail e x} {k : Sail e y} {q : Duo x y (v.arena T.R)}

variable [Serre.Available.{0}]

theorem Launched.deliver [Bond] (g : Launched Q f θ i k q)
    (money : Wealth M) (ci : v.st.U.CI)
    (basic : Q.Basic) (A : Aura Q f.paint) (E : Parity Q f.paint)
    (nx : 0 ≤ x.H) (ny : 0 ≤ y.H) :
    Radiance Q f.paint i k q
      (Q.envelope (v := v.arena T.R) (frame T) θ) := by
  have file : (booth Q i k).Files q (chart v T Q θ) (clock e) := by
    intro b a ha j hj
    obtain ⟨_, _, o⟩ := exists_faces i k ha
    rw [o.opens, g.schedule o]
    have r := g.row_aux basic nx ny ha hj
    exact A.charged r.audience (o.fund r) T
  exact {
    valid := by
      have h := Bond.valid money ci (clock_valid basic.eagle) file
      exact h
    row ha _ hj := g.row_aux basic nx ny ha hj
    ready ha j hj := (file _ _ ha j hj).toReady
    pays := by
      intro b b' a a' p p' ha ha' l r z
      obtain ⟨_, _, o⟩ := exists_faces i k ha
      have t := g.row_aux basic nx ny ha (j := b) ⟨p, le_rfl⟩
      have t' := g.row_aux basic nx ny ha' (j := b') ⟨p', le_rfl⟩
      change ((booth Q i k).chest a).Earns ((booth Q i k).chest a') z
      rw [o.opens, (o.move l r).opens]
      exact E.earns t.audience t'.audience _ (o.valid t) z
    natural := by
      intro b b' a a' ha ha' l r j h h' _ z m
      obtain ⟨_, _, o⟩ := exists_faces i k ha
      have o' := o.move l r
      have t := g.row_aux basic nx ny ha h
      have t' := g.row_aux basic nx ny ha' h'
      change (let X := (booth Q i k).chest a
              let Y := (booth Q i k).chest a'
              X.map Y z ≫ₐ Y.beta Ω j m = X.beta Ω j m ≫ₐ X.deltaMap Ω j Y z)
      rw [o.opens, o'.opens]
      exact E.natural T t.audience t'.audience (o.valid t) h.1
        (o.fund t) (o'.fund t') z m
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
