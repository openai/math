module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Clef
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.KitSplit

/-!
# Harps

A realization of the ambient stamps of a spark, using a family
of spectator isomorphisms, respecting the station calibrations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter Mirror Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F}

section

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

def Vocalist.parcelMerge (q : Vocalist R p C) (S : FieldSetup F)
    {A B E} (h : CatWords A B E) :
    IsoA ((q.vox.parcel S A) ⊗ₒ (q.vox.parcel S B)) (q.vox.parcel S E) :=
  q.rep.stackMul (S.chassis.brocade R Badge.chip (fun i => zoomMicro i.2) ⊤) h

variable [StarTensor C] [WindowTensor C]
  {z : Badge → ℕ} {g : Gear} {b : Book g.N Badge}

namespace Spark

structure Harp (q : Vocalist R p C) (k : Spark S q.vox z g b) where
  clef : Tone.Clef g C
  tuner : ∀ A : Badges, Tone.Tuner clef (k.amb.v A) (q.vox.parcel S (A.withZoom z))
  pad {A B E} : CatWords A B E → IsoA (tuner E).pad ((tuner A).pad ⊗ₒ (tuner B).pad)

variable {q : Vocalist R p C} {k : Spark S q.vox z g b}

structure Harp.Valid (r : Harp q k) (mask : Badges) : Prop where
  sp (A) : A ⊆ mask → (k.stamp A).sp = (r.tuner A).sp
  factor (A) : A ⊆ mask → (k.stamp A).factor = len _ (win 1 (r.tuner A).pad)
  matches' {A B E} (h : CatWords A B E) : E ⊆ mask →
    (r.tuner A).Matches (r.tuner B) (r.tuner E)
      (k.amb.mul A B E) (q.parcelMerge S (h.zoom_in z)).inv (r.pad h)

lemma Harp.Valid.mono {r : Harp q k} {a b} (h : r.Valid a) (e : b ⊆ a) :
    r.Valid b where
  sp _ i := h.sp _ (i.trans e)
  factor _ i := h.factor _ (i.trans e)
  matches' _ i := h.matches' _ (i.trans e)

end Spark

end

namespace Spark

variable {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)]
    [∀ i, TailTensor (C i)] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {z : I → Badge → ℕ} {g : I → Gear} {b : ∀ i, Book (g i).N Badge}

def Plugged (q : ∀ i, Vocalist R p (C i))
    (k : ∀ i, Spark S (q i).vox (z i) (g i) (b i))
    (U : UFrame I) (mask : Badges) : Prop :=
  ∃ r : ∀ i, Harp (q i) (k i), ∀ᶠ i in U.f, (r i).Valid mask

lemma Plugged.mono {q : ∀ i, Vocalist R p (C i)}
    {k : ∀ i, Spark S (q i).vox (z i) (g i) (b i)}
    {U mask a} (h : Plugged q k U mask) (e : a ⊆ mask) : Plugged q k U a := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,hr.mono fun _ hi => hi.mono e⟩

end Spark

end OAI.NumberTheory.Langlands.LatticeModifications
