module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Notch
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.EmptyRole
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.EchoSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.RadioYoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.RadioSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Blunt

/-!
# Broadcast at all stands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier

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
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

variable [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l)

include pier

lemma anthems (P) (v : Viewport U) {X : Role U r} {N : Stand r.v Z}
    (h : X.Stall N) :
    X.Anthems f P v N :=
  stall_induction (goal := fun X N => X.Anthems f P v N)
    (fun _ _ h => Role.nilSong h.slots _ _ _)
    (fun _ _ _ h => Role.airwaves pier h _ _)
    (fun _ N _ s => s.anthems N)
    X N h

variable (b : Audio f C P v)

lemma ready {X : Role U r} {N : Stand r.v Z} (h : X.Stall N) : X.Ready b N :=
  (pier.anthems P v h).ready (Role.channel b)

lemma forecast (r : Station I l y) : Forecast r b where
  mint h := Role.assured_mint pier h (pier.ready b h)
  coarse h := Role.coarse_band pier b h
  empty h := Role.nilCost h.slots _ b

lemma echoes {X : Role U r} {N : Stand r.v Z} (h : X.Stall N) : X.Echoes b N :=
  stall_induction (goal := fun X N => X.Echoes b N)
    (fun _ _ _ j => False.elim ((Finset.notMem_empty _) j.2))
    (fun _ _ _ h => Role.echo pier b h)
    (fun _ _ h s => s.echo
      (pier.ready b (s.stall_left h)) (pier.ready b (s.stall_right h)))
    X N h

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier
