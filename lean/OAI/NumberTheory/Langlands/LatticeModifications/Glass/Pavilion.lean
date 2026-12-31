module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Recording.WalkOn
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Takings
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio.MintDisc

/-!
# The main stage pavilion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

def Theater.Running (h : Theater N v) (f : Fleet R p) :=
  ∀ k, Live f U _ v.width (Function.curry h.z k) (h.step k) (h.hall k).grille

def Theater.In (h : Theater N v) (X : Role U r) :=
  ∀ k, X.A ⊆ (h.hall k).actors

omit [Serre.Available] [VelocityKit] in
lemma Theater.Running.restrict (g : h.Running f) {L} (l : L ⊆ Z) :
    (h.restrict l).Running f :=
  fun k => g (liftSlot l k)

omit [Serre.Available] [VelocityKit] [GenericKit] in
lemma Theater.In.restrict (g : h.In X) {Y : Role U r} (e : Y.A ⊆ X.A) {L} (l : L ⊆ Z) :
    (h.restrict l).In Y :=
  fun k => e.trans (g (liftSlot l k))

lemma Role.Dress.backer [U.CI] (pier : Pier.{u} f l) (fc : Forecast r b)
    {k} {N : Stand r.v {k}} {c : Cast {k}} {h : Theater N v}
    (d : X.Dress N c) (i : h.In X) :
    Backer X b (h.hall (one k)) (c.lead (one k)) where
  visit := d.visit
  pace := d.pace _
  sub := i _
  mint := by rw [stand_only]; exact fc.mint d.toStall
  revenue := takings pier b d.visit (d.pace _)

def mute : Singer.Pitch := ⟨fun _ => 0, antitone_const, fun _ => le_rfl, fun _ => zero_le_one⟩

namespace Theater

abbrev Staff (h : Theater N v) := ∀ k, Pitcher (h.hall k).Seat

def chord (o : h.Staff) : Pitcher h.Seat :=
  fun i s => gather (fun _ => mute) (fun k => o k i (s k))

omit [Serre.Available] [GenericKit] [VelocityKit] in
lemma chord_lead (o : h.Staff) (c : Cast Z) (i s k) :
    chord o i s (c.lead k) = o k i (s k) (c.lead k) :=
  gather_eq _ _ _ (c.slot k)

def Compact (o : h.Staff) (D : Program) (c : Cast Z) :=
  ∀ k, ∀ᶠ i in U.f, ∀ s, o k i s (c.lead k) ∈ D.scale.book

end Theater

/-- A part recorded at a role, ready for the Ramsey and fee lotteries. -/
structure Role.Spoken (D : Program) (c : Cast Z) (o : h.Staff)
    (T : X.Tickets b h.Seat) : Prop where
  dress : X.Dress N c
  inside : h.In X
  compact : Theater.Compact o D c
  fire : Fire D c (Theater.chord o) T

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    [∀ i, Subsingleton (Eval (C i))] [U.CI]
    {k : ℕ} {N : Stand r.v {k}} {c : Cast {k}} {h : Theater N v}
    (pier : Pier.{u} f l) (fc : Forecast r b)

include pier fc
lemma Role.Recording.spoken (run : h.Running f) (inside : h.In X)
    (d : X.Dress N c)
    {pitch : BandPitch (N.atSlot (one k))} {T : X.Line b (N.atSlot (one k))}
    (rec' : Recording (only h.z) d.slots (c.lead (one k)) D
      (h.hall (one k)).tier pitch T) (o : h.Staff)
    (match' : o (one k) = singlePitch pitch _) :
    Spoken D c o (singleFile (replay T (h.hall (one k)))) where
  dress := d
  inside := inside
  compact i := by
    obtain rfl : i = one k := Subsingleton.elim ..
    rw [match']
    exact rec'.book
  fire := by
    have fire := rec'.walkon (d.backer pier fc inside) pier.ok (run _)
    refine fire.congr (.of_forall fun _ => rfl) (.of_forall fun i s a ha => ?_)
    rw [← match']
    have slot : a.slot = k := Finset.mem_singleton.mp
      (d.slots.le (Finset.mem_image_of_mem _ ha))
    symm
    exact gather_eq _ _ (one k) slot

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
