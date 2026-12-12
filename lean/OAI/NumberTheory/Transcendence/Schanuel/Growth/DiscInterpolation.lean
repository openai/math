module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ExactIntervals
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc

/-!
# Transport of disc interpolation on order intervals

When a contraction preserves the difference in length across an interval,
interpolation commutes with the contraction throughout the interval.
-/

public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

variable {ι : Type*}

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

/-- Criterion for commuting with disks on retained intervals.

For example if we project from register X to Y (forward), it is enough to
verify: D contracts, meets are preserved, clouds are preserved, taking the
image of a disk and then refilling from the boundary gives a pointwise lower
bound for the image. This will suffice on any order interval whose length
doesn't drop. Similarly in the opposite orientation (back).
-/
structure DiscContraction (F : LimitState B X → LimitState B Y) : Prop extends IntervalContraction F where
  disks {x} (hx : Disc x) : SubDisc (F ∘ x) ∨ SuperDisc (F ∘ x)

namespace DiscContraction

variable {F : LimitState B X → LimitState B Y} (hF : DiscContraction F)

include hF

/-- Disk preservation when the length change is constant. -/
theorem disc_of_length {x} (hx : Disc x) {c : RealGerm B.U}
    (he : ∀ z, (F (x z)).length - (x z).length = c) :
    Disc (fun z => F (x z)) := by
  have h := hF.disks hx
  have hc : HasContinuousRep (F ∘ x) := h.elim (·.hasContinuousRep) (·.hasContinuousRep)
  have hg := hc.disc_discExtension
  refine hg.congr fun z => ?_
  have e := (hg.levelShade_length.sub hx.levelShade_length).const_of_rim
    (a := c) (fun ζ => by rw [hc.discExtension_rim]; exact he _) z
  have e' : (discExtension (F ∘ x) z).length = (F (x z)).length :=
    sub_left_inj.mp (e.trans (he z).symm)
  rcases h with s|s
  · exact (LimitState.eq_of_length_le (s.le z) e'.le).symm
  · exact LimitState.eq_of_length_le (s.ge z) e'.ge

theorem disc {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : Disc x) (hm : ∀ z, x z ∈ Set.Icc a b) :
    Disc (fun z => F (x z)) := by
  refine hF.disc_of_length hx (c := (F (x 0)).length - (x 0).length) fun z => ?_
  linarith [hF.length_sub h (hm 0) (hm z)]

end DiscContraction

/-- Comparison with arbitrary lower endpoint. -/
theorem Disc.lower_of_rim {x : (ι → ClosedUnitDisc) → LimitState B X} (hx : Disc x) {a : LimitState B X}
    (hr : ∀ ζ, a ≤ x (rim ζ)) (z) : a ≤ x z := by
  have u := (hr 1).trans (hx.band _).upper
  let a' := a ⊔ LimitState.anchor B X 0
  have d : Disc (fun _ => a') := .const
    ⟨zero_le_one, le_sup_right, sup_le u (LimitState.anchor_mono zero_le_one)⟩
  exact le_sup_left.trans (d.le_of_rim hx
    (fun ζ => sup_le (hr ζ) (hx.band _).lower) z)

theorem Disc.upper_of_rim {x : (ι → ClosedUnitDisc) → LimitState B X} (hx : Disc x) {b : LimitState B X}
    (hr : ∀ ζ, x (rim ζ) ≤ b) (z) : x z ≤ b := by
  have l := (hx.band _).lower.trans (hr 1)
  let b' := b ⊓ LimitState.anchor B X 1
  have d : Disc (fun _ => b') := .const
    ⟨zero_le_one, le_inf l (LimitState.anchor_mono zero_le_one), inf_le_right⟩
  exact (hx.le_of_rim d (fun ζ => le_inf (hr ζ) (hx.band _).upper) z).trans
    inf_le_left

theorem HasContinuousRep.extendBoundary_mem {x : (ι → Circle) → LimitState B X} (hx : HasContinuousRep x)
    {a b} (hm : ∀ ζ, x ζ ∈ Set.Icc a b) (z) :
    extendBoundary x z ∈ Set.Icc a b :=
  ⟨hx.disc_extendBoundary.lower_of_rim (fun ζ => by rw [hx.extendBoundary_rim]; exact (hm ζ).1) z,
   hx.disc_extendBoundary.upper_of_rim (fun ζ => by rw [hx.extendBoundary_rim]; exact (hm ζ).2) z⟩

namespace DiscContraction

variable {F : LimitState B X → LimitState B Y} (hF : DiscContraction F)

include hF

theorem extendBoundary_eq {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : HasContinuousRep x) (hm : ∀ ζ, x ζ ∈ Set.Icc a b) (z) :
    extendBoundary (fun ζ => F (x ζ)) z = F (extendBoundary x z) :=
  ((hF.disc h hx.disc_extendBoundary (hx.extendBoundary_mem hm)).eq_extendBoundary
    (loop := fun ζ => F (x ζ))
    (fun ζ => congrArg F (hx.extendBoundary_rim ζ)) z).symm

theorem disc_iff_on_rim {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : HasContinuousRep (fun ζ => x (rim ζ))) (hm : ∀ z, x z ∈ Set.Icc a b) :
    Disc (fun z => F (x z)) ↔ Disc x := by
  refine ⟨fun d => ?_, fun d => hF.disc h d hm⟩
  refine hx.disc_extendBoundary.congr fun z => ?_
  apply hF.injOn h (hx.extendBoundary_mem (fun _ => hm _) z) (hm z)
  rw [← hF.extendBoundary_eq h hx (fun _ => hm _)]
  exact d.discExtension_eq z

theorem disc_iff {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : HasContinuousRep x) (hm : ∀ z, x z ∈ Set.Icc a b) :
    Disc (fun z => F (x z)) ↔ Disc x :=
  hF.disc_iff_on_rim h hx.on_rim hm

end DiscContraction

/-! ### Grades -/

section

variable {Q K : ι → Type}
variable [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
variable [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {e : ∀ i, X i ≃ Q i × K i}
variable {L : Type*} [TopologicalSpace L]

theorem gradeQuotient_continuous {A : StateSpace} {W U V : Type} (e : W ≃ U × V) :
    Continuous (StateSpace.gradeQuotient (A := A) e) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
    simpa using StateSpace.dist_gradeQuotient e x y)).continuous

theorem HasContinuousRep.gradeQuotient {x : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (he : Tile e) :
    HasContinuousRep (fun z => (x z).gradeQuotient e) :=
  let ⟨p,hp,hc,hs⟩ := hx
  ⟨fun i z => StateSpace.gradeQuotient (e i) (p i z),
   fun i => (gradeQuotient_continuous (e i)).comp (hp i),
   fun i z => (hc i z).gradeQuotient (he i), fun z => (hs z).gradeQuotient he⟩

theorem gradeKernel_continuous {A : StateSpace} {W U V : Type} (e : W ≃ U × V) :
    Continuous (StateSpace.gradeKernel (A := A) e) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
    simpa using StateSpace.dist_gradeKernel e x y)).continuous

theorem HasContinuousRep.gradeKernel {x : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (he : Tile e) :
    HasContinuousRep (fun z => (x z).gradeKernel e) :=
  let ⟨p,hp,hc,hs⟩ := hx
  ⟨fun i z => StateSpace.gradeKernel (e i) (p i z),
   fun i => (gradeKernel_continuous (e i)).comp (hp i),
   fun i z => (hc i z).gradeKernel (he i), fun z => (hs z).gradeKernel he⟩

variable {x : (ι → ClosedUnitDisc) → LimitState B X}

theorem HasContinuousRep.discExtension_gradeQuotient (hx : HasContinuousRep x) (he : Tile e) (z) :
    discExtension (fun z => (x z).gradeQuotient e) z ≤ (discExtension x z).gradeQuotient e :=
  (LimitState.le_gradeQuotient he).mpr (hx.map_discExtension (hx.gradeQuotient he)
    (fun ζ => LimitState.map_proj he (x (rim ζ))) z)

theorem HasContinuousRep.discExtension_gradeKernel (hx : HasContinuousRep x) (he : Tile e) (z) :
    (discExtension x z).gradeKernel e ≤ discExtension (fun z => (x z).gradeKernel e) z :=
  (LimitState.gradeKernel_le he).mpr ((hx.gradeKernel he).map_discExtension hx
    (fun ζ => LimitState.map_incl he (x (rim ζ))) z)

theorem SuperDisc.gradeQuotient (hx : SuperDisc x) (he : Tile e) :
    SuperDisc (fun z => (x z).gradeQuotient e) where
  hasContinuousRep := hx.hasContinuousRep.gradeQuotient he
  ge z := (hx.hasContinuousRep.discExtension_gradeQuotient he z).trans (LimitState.gradeQuotient_mono he (hx.ge z))

theorem SubDisc.gradeKernel (hx : SubDisc x) (he : Tile e) :
    SubDisc (fun z => (x z).gradeKernel e) where
  hasContinuousRep := hx.hasContinuousRep.gradeKernel he
  le z := (LimitState.gradeKernel_mono he (hx.le z)).trans (hx.hasContinuousRep.discExtension_gradeKernel he z)

theorem Disc.gradeQuotient (hx : Disc x) (he : Tile e) {a : RealGerm B.U}
    (hl : ∀ z, ((x z).gradeQuotient e).length = a) :
    Disc (fun z => (x z).gradeQuotient e) :=
  (hx.superDisc.gradeQuotient he).disc hl

theorem Tile.discContraction_gradeQuotient (he : Tile e) :
    DiscContraction (LimitState.gradeQuotient (B := B) e) where
  toIntervalContraction := LimitState.intervalContraction_gradeQuotient he
  disks hx := .inr (hx.superDisc.gradeQuotient he)

theorem Disc.gradeKernel (hx : Disc x) (he : Tile e) {a : RealGerm B.U}
    (hl : ∀ z, ((x z).gradeKernel e).length = a) :
    Disc (fun z => (x z).gradeKernel e) :=
  (hx.subDisc.gradeKernel he).disc hl

theorem Tile.discContraction_gradeKernel (he : Tile e) :
    DiscContraction (LimitState.gradeKernel (B := B) e) where
  toIntervalContraction := LimitState.intervalContraction_gradeKernel he
  disks hx := .inl (hx.subDisc.gradeKernel he)

theorem HasContinuousRep.inf {x y : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (hy : HasContinuousRep y) :
    HasContinuousRep (fun z => x z ⊓ y z) :=
  ((hx.pack hy).gradeQuotient Tile.diff).congr (fun _ => LimitState.gradeQuotient_diff ..)

theorem SuperDisc.inf {y} (hx : SuperDisc x) (hy : SuperDisc y) :
    SuperDisc (fun z => x z ⊓ y z) := by
  simp_rw [← LimitState.gradeQuotient_diff]
  exact (hx.pack hy).gradeQuotient Tile.diff

theorem Disc.inf {y} (hx : Disc x) (hy : Disc y) {a : RealGerm B.U}
    (hl : ∀ z, (x z ⊓ y z).length = a) :
    Disc (fun z => x z ⊓ y z) :=
  (hx.superDisc.inf hy.superDisc).disc hl

theorem HasContinuousRep.sup {x y : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (hy : HasContinuousRep y) :
    HasContinuousRep (fun z => x z ⊔ y z) :=
  ((hx.pack hy).gradeKernel Tile.diff).congr (fun _ => LimitState.gradeKernel_diff ..)

theorem SubDisc.sup {y} (hx : SubDisc x) (hy : SubDisc y) :
    SubDisc (fun z => x z ⊔ y z) := by
  simp_rw [← LimitState.gradeKernel_diff]
  exact (hx.pack hy).gradeKernel Tile.diff

theorem Disc.sup {y} (hx : Disc x) (hy : Disc y) {a : RealGerm B.U}
    (hl : ∀ z, (x z ⊔ y z).length = a) :
    Disc (fun z => x z ⊔ y z) :=
  (hx.subDisc.sup hy.subDisc).disc hl

end

theorem LimitState.discContraction_inf (y : LimitState B X) (hy : LimitState.Band 0 1 y) :
    DiscContraction (fun x => x ⊓ y) where
  toIntervalContraction := LimitState.intervalContraction_inf y
  disks hx := .inr (hx.superDisc.inf (Disc.const hy).superDisc)

theorem LimitState.discContraction_sup (y : LimitState B X) (hy : LimitState.Band 0 1 y) :
    DiscContraction (fun x => x ⊔ y) where
  toIntervalContraction := LimitState.intervalContraction_sup y
  disks hx := .inl (hx.subDisc.sup (Disc.const hy).subDisc)
