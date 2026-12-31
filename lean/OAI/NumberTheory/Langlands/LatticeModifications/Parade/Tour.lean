module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Garland
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
# Touring preparations of a chamber palette

For a fixed eligible palette, resolutions by palettes framing it
are all connected at the level of *individual arithmetic seats*,
using two basic moves: same-Snap palette inclusion, and same-palette
Pass. We settle on a tempo: the two given choices must have the same
final tempo.

Used for comparing measurements on earlier arithmetic sections themselves;
also proves a palette restriction lemma for any Pass.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open FieldSetup Scope.Quake Supply
open Lander Author Album Snap
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U} {border : Legend.Patch l}

lemma pass_smaller {a a' : b.Snap} {f g : Face} {r : ℝ} (h : Pass g a a' r)
    (i : f ⊆ g) (n : f.Nonempty) (e : f.slots = g.slots) :
    Pass f a a' r :=
  ⟨h.source.mono i n, h.target.mono i n, h.deck, h.cofinal,
    fun _ => id, rfl, h.rate.enlarges, h.rate.pos,
    h.rate.rate.mono i e (.of_forall fun _ _ => id)⟩

/-- Preparation at palette f with colors t. All preparation colors
must satisfy R (typically legal chamber colors). -/
structure Preparation (b : Album x U) (q : l.Quake) (R' : S.clock.Color → Prop)
    (j : ℕ) (f : Face) (t : Col → S.clock.Color) where
  g : Face
  u : Col → S.clock.Color
  a : b.Snap
  array : Arrayed R' j g u
  frames : Frames f t g u
  seat : Seat q j g (left u) a

namespace Preparation

open CategoryTheory.Langlands

variable {q : l.Quake} {R' : S.clock.Color → Prop} {j : ℕ} {f : Face} {t : Col → S.clock.Color}

/-- Two primitive directed moves. -/
def Step (A B : Preparation b q R' j f t) : Prop :=
  (A.a = B.a ∧ A.u = B.u ∧ A.g ⊆ B.g) ∨
  (A.g = B.g ∧ Keeps A.g A.u B.g B.u ∧ Pass A.g A.a B.a 1)

abbrev Joined (A B : Preparation b q R' j f t) : Prop :=
  Relation.EqvGen Step A B

private def move (A : Preparation b q R' j f t) {a : b.Snap}
    (e : a.sight = A.a.sight) (l : a.Lane A.g) : Preparation b q R' j f t :=
  { A with a := a, seat := ⟨A.seat.palette, (by
      change Poses _ _ _ a.sight.2
      rw [e]
      exact A.seat.poses), l⟩ }

private lemma side (A : Preparation b q R' j f t) {a : b.Snap}
    (h : Sidestep A.g A.a a) (l : a.Lane A.g) :
    Joined A (move A h.same.symm l) := by
  obtain ⟨a₁, a₂, h₁, h₂, h₃⟩ := h
  have i : Keeps A.g A.u A.g A.u := ⟨fun _ => id, fun _ _ => rfl⟩
  refine .trans _ (move A h₁.same h₁.source) _ ?_ ?_
  · exact .symm _ _ (.rel _ _ (.inr ⟨rfl, i, h₁.toPass⟩))
  refine .trans _ (move A (h₂.same.symm.trans h₁.same) h₂.target) _ ?_ ?_
  · exact .rel _ _ (.inr ⟨rfl, i, h₂.toPass⟩)
  · exact .symm _ _ (.rel _ _ (.inr ⟨rfl, i, h₃.toPass⟩))

variable [LocalCore C] [SemTensor C] [TailTensor C]
  (en : b.Enlisted border) (sky : P.ClearSkies)
include en sky

private lemma same (A B : Preparation b q R' j f t) (e : A.g = B.g)
    (k : Keeps A.g A.u B.g B.u) (t : A.a.lastTempo = B.a.lastTempo) :
    Joined A B := by
  have l : B.a.Lane A.g := e ▸ B.seat.lane
  have jog := (k.lefts.hop q).runs A.seat.poses B.seat.poses
  obtain ⟨a₁,a₂,h₁,h₂,h₃⟩ := en.maneuver A.seat.lane l t
    (sky.crosses en.warm A.seat.lane.fits l.fits A.array.slots jog)
  rw [e] at h₂
  exact .trans _ _ _ (side A h₁ h₃.source)
    (.trans _ (move B h₂.same.symm (e ▸ h₃.target)) _ (.rel _ _ (.inr ⟨e, k, h₃⟩))
      (.symm _ _ (side B h₂ (e ▸ h₃.target))))

private lemma incl (A B : Preparation b q R' j f t)
    (k : Keeps A.g A.u B.g B.u) (tempo : A.a.lastTempo = B.a.lastTempo) :
    Joined A B := by
  have keeps : Keeps A.g A.u A.g B.u := ⟨fun _ => id, k.agree⟩
  let small : Preparation b q R' j f t := ⟨A.g, B.u, B.a,
    ⟨A.array.slots, fun i hi => B.array.column i (k.subset hi)⟩,
    A.frames.trans keeps,
    ⟨A.array.slots, fun i hi => B.seat.palette.column i (k.subset hi)⟩,
    B.seat.poses, B.seat.lane.mono k.subset A.array.nonempty⟩
  exact .trans _ _ _ (same en sky A small rfl keeps tempo)
    (.rel _ _ (.inl ⟨rfl,rfl,k.subset⟩))


variable [Serre.Available.{0}] (air : b.Airworthy border)
  (seats : ∀ {g u}, Arrayed R' j g u → ∀ (w : Tempo U), w.Valid →
    ∃ a : b.Snap, Seat q j g (left u) a ∧ a.lastTempo = w)
include air seats

private lemma split (A B : Preparation b q R' j f t)
    (d : Disjoint (A.g \ f) B.g) (tempo : A.a.lastTempo = B.a.lastTempo) :
    Joined A B := by
  obtain ⟨u, arr, l, e⟩ := A.array.splice B.array (by
    intro i hi hj
    have hf : i ∈ f := by
      by_contra n
      exact Finset.disjoint_left.mp d (Finset.mem_sdiff.mpr ⟨hi,n⟩) hj
    exact (A.frames.keeps.agree i hf).symm.trans (B.frames.keeps.agree i hf))
  obtain ⟨a, s, e₀⟩ := seats arr _ (air.service _ A.seat.lane).tempo
  let Z : Preparation b q R' j f t := ⟨_, u, a, arr, A.frames.trans l, s⟩
  exact .trans _ _ _ (incl en sky A Z l e₀.symm) (.symm _ _ (incl en sky B Z e (e₀.trans tempo).symm))


theorem connected (o : IsOpen {x | R' x}) (f₀ : Arrayed R' j f t)
    (A B : Preparation b q R' j f t) (tempo : A.a.lastTempo = B.a.lastTempo) :
    Joined A B := by
  obtain ⟨g,u,arr,d,fr⟩ := f₀.grow (A.g ∪ B.g) o
  obtain ⟨a, s, e⟩ := seats arr _ (air.service _ A.seat.lane).tempo
  let Z : Preparation b q R' j f t := ⟨_,u,a,arr,fr,s⟩
  have d' : Disjoint (Z.g \ f) (A.g ∪ B.g) := d
  obtain ⟨d₁,d₂⟩ := Finset.disjoint_union_right.mp d'
  exact .trans _ _ _ (.symm _ _ (split en sky air seats Z A d₁ e))
    (split en sky air seats Z B d₂ (e.trans tempo))

end Preparation
end OAI.NumberTheory.Langlands.LatticeModifications.Parade
