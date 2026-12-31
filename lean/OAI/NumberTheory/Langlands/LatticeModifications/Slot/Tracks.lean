module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.RatesRoll
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep

/-!
# Tracks of samples in a lot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open scoped Ac
open Filter BLine Cyc
open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
open Scope.Quake
local notation "o" => Cyc.base p 0
variable {a : S.QuakeShape}
  {T δ D : ℝ} {target : Set (Cyc.K p)}
  {H : Chamber (base p 0) target T δ D}
variable {L : Lot S} {n : ℕ} {t : ℤ → S.clock.Panel → StringTag p} {dc : ℝ}
  (e : Engine a t dc)
open MGL Rates

namespace Lot

variable (L)

abbrev roll : Roll := ⟨L.A, L.x, L.lens.micro, L.s.score, L.P⟩

abbrev Jobs := L.roll.job S.chassis

abbrev song {q : l.Quake} (P : Pose q) : Routes L.Jobs p := fun i =>
  (P.site L.s i.1).songs (L.s.color i.1.1.col) (L.Jobs i).m (L.Jobs i).l

variable (i : L.roll.Index)

abbrev side := L.s.side i.1.1.col

variable (r : (L.Jobs i).Row)

abbrev dial := S.dial (L.s.color i.1.1.col)
  (S.chassis.variant (L.Jobs i).m (L.Jobs i).l r)

abbrev part := S.chassis.summand (L.Jobs i).m (L.Jobs i).l r

abbrev track (X : l.Plate a (L.side i)) : Traj p ((L.Jobs i).Axis r) :=
  X.path (L.dial i r) (L.part i r) ((L.Jobs i).shift r)

variable {τ : S.clock.Panel → StringTag p}

/-- The plate for this job represents the offset site. -/
structure Tracks (P : Pose (a.play l τ)) (X : l.Plate a (L.side i)) : Prop where
  presents : (a.play l τ).Presents X (P.pair.string (L.side i))
  label : toAuto X.h = (P.site L.s i.1).label

abbrev player (P : Pose (a.play l τ)) : l.Plate a (L.side i) := (P.site L.s i.1).plate

lemma tracks_player (P : Pose (a.play l τ)) : L.Tracks i P (L.player i P) :=
  ⟨presents_plate .., Site.toAuto_base ..⟩

lemma Tracks.realized {L i} {P : Pose (a.play l τ)} {X}
    (h : Tracks L i P X) : X.Realized :=
  ⟨τ, _, h.presents⟩

/-- Tier-wise conditioning, independent of the actual quake tags. -/
structure Ready (l : S.Scope p) (a : S.QuakeShape) (n : ℕ) : Prop where
  sorted (i : L.roll.Index) (r : (L.Jobs i).Row) : (L.dial i r).Sorted p a (L.side i)
  bounded {τ : S.clock.Panel → StringTag p} {P : Pose (a.play l τ)} (hp : L.Has n P)
      (i : L.roll.Index) (r : (L.Jobs i).Row) {X} (hx : L.Tracks i P X) :
    (L.track i r X).Bounded (L.Jobs i).m.coarse

end Lot

lemma Lot.prod_mass (L : Lot S) :
    ∏ i, (L.Jobs i).mass = L.dose :=
  L.roll.prod_mass _

lemma Stable.fast {I : Type*} {U : UFrame I} {m : I → Lot S} (h : Stable p U a m) :
    FastJobs U (fun i => (m i).Jobs) := by
  obtain ⟨A, x, eq, hb⟩ := h
  have e : (fun i => (m i).roll) = (fun i =>
      Roll.mk A x (m i).lens.micro (m i).s.score (m i).P) := by
    funext i; rw [← (eq i).1, ← (eq i).2]
  change (fun r : I → Roll => FastJobs U (fun i => (r i).job S.chassis)) (fun i => (m i).roll)
  rw [e]
  refine fast_roll _ _ _ _ _ _ _ (fun b hx => (hb b hx).1) ?_
  intro b hx
  obtain ⟨_, hh⟩ := (hb b hx).2
  exact hh.mono fun _ h => h.1

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
