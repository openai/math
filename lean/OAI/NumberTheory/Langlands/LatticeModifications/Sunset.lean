module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut

/-!
Canonical exact unary signets.

A `Sunset` fixes **one** positive depth (via its chosen parameter) and a
floor. Each quake gives an exact signet at this same depth. The signet
is made by trying to realize each tag by a polynomial. `Fits` says
this works at every tag. When it does, it does so **exactly**.

The resulting unary ordnance depends on a neutral quake.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Polynomial

abbrev Wall.FieldOver.evalAt {G : Ground} (K : FieldOver G) (t : unitBall K.K) :
    G.k[X] →ₐ[G.k] unitBall K.K := aeval t

namespace FieldSetup.Scope.Quake

variable {l : S.Scope p} (q : l.Quake)

def SoundWave : Prop := ∀ d, Neutral l.perm (q.profile d).word

abbrev rise (h : q.SoundWave) : Rise l Unit :=
  Rise.single q.shape h

abbrev form (h : q.SoundWave) : Shape (l.roster Unit) :=
  (q.rise h).shape (q.rise h).base

/-- The cropped quake with both sides replaced by side `d`. -/
abbrev bank (d : Bool) : l.Quake where
  shape := {
    q.shape with
    order := fun _ => q.shape.order d
    nodup := fun _ => q.shape.nodup d
    mem := fun _ => q.shape.mem d
  }
  tag := q.tag

lemma same_bank (d s : Bool) : q.Same d (q.bank d) s :=
  ⟨rfl, rfl, rfl⟩

lemma bank_ordinary (d) : (q.bank d).shape.Ordinary := rfl

variable {q}

lemma SoundWave.bank (h : q.SoundWave) (d) : (q.bank d).SoundWave := fun _ => h d

theorem Same.bank_eq {r : l.Quake} {d s} (h : q.Same d r s) (hr : r.shape.Ordinary) :
    q.bank d = r := by
  refine Quake.ext (QuakeShape.ext ?_ h.step) h.tag
  funext b
  apply h.order.trans
  cases s <;> cases b <;> first | rfl | exact hr | exact hr.symm

end FieldSetup.Scope.Quake

@[ext]
structure Sunset (l : S.Scope p) where
  t : unitBall l.field.K
  nonzero : t ≠ 0
  small : ‖t‖ < 1
  floor : ℕ

namespace Sunset

variable {l : S.Scope p} (s : Sunset l)

def Tagged (z : StringTag p) (u : l.ground.k[X]) : Prop :=
  u.eval 0 = 0 ∧ z.α = (p : ℕ) - WittVector.teichmuller p.val (l.field.evalAt s.t u)

def Taggable (z : StringTag p) : Prop := ∃ u, s.Tagged z u

def Fits (q : l.Quake) : Prop := ∀ j, s.Taggable (q.tag j)

open Classical in
def polynomial (z : StringTag p) : l.ground.k[X] :=
  if h : s.Taggable z then h.choose else 0

theorem Taggable.tagged {s : Sunset l} {z} (h : s.Taggable z) : s.Tagged z (s.polynomial z) := by
  rw [polynomial, dite_eq_left h]
  exact h.choose_spec

theorem zero (z) : (s.polynomial z).eval 0 = 0 := by
  by_cases h : s.Taggable z
  · exact h.tagged.1
  rw [polynomial, dite_eq_right h, Polynomial.eval_zero]

abbrev stamp (q : l.Quake) : Signet l Unit where
  t := s.t
  nonzero := s.nonzero
  small := s.small
  q _ j := s.polynomial (q.tag j)
  vanish _ _ := s.zero _
  N _ _ := none

abbrev diadem (q : l.Quake) (h) : Diadem (q.rise h) :=
  ⟨s.stamp q, s.floor⟩

abbrev ord (q : l.Quake) (h) : Ordnance (q.form h) :=
  (s.diadem q h).A

variable {s} {q : l.Quake}

lemma Fits.bank (h : s.Fits q) (d) : s.Fits (q.bank d) := h

theorem Fits.stamp (h : s.Fits q) : (s.stamp q).Fits (fun _ => q.tag) := by
  intro _ j
  refine ⟨0, ?_⟩
  rw [mul_zero, add_zero]
  exact (h j).tagged.2

theorem Fits.active (h : s.Fits q) (h' : q.SoundWave) :
    (s.ord q h').Active
      ((q.rise h').scene (q.rise h').base (fun _ => q.tag)) s.t :=
  (s.stamp q).active _ _ _ _ h.stamp

end Sunset
end OAI.NumberTheory.Langlands.LatticeModifications
