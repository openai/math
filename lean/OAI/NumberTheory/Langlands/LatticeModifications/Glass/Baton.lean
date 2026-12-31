module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pavilion

/-!
# A baton across plain words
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
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

namespace Theater

def openSeat (h : Theater N v) (i) (s : h.Seat i) :=
  ∀ k, (h.hall k).openSeat i (s k)

end Theater

/-- A single panel across plain roles. -/
structure Baton (b : Audio f C P v) (h : Theater N v) (D : Program) where
  panel (k) : Audio.Panel b (N.atSlot k)
  hit (k : Z) (A) (x : r.Valid U A) (a : Badge) (e : Plays A k) :
    Tempo r U (N.atSlot k) A a → (plain x).Rich b (N.atSlot k).stand →
      Recording (Function.curry h.z k) e a D (h.hall k).tier
        (panel k).pitch ((panel k).word D.H x)

lemma get_baton [U.CI] (pier : Pier.{u} f l) (slow : f.SlowService.{u} l)
    (b : Audio f C P v) (h : Theater N v) (D : Program) :
    Nonempty (Baton b h D) := by
  choose p e using fun k => Audio.record pier slow b (h.center k) D (h.hall k).tier
  exact ⟨p, e⟩

namespace Baton

variable (g : Baton b h D)

def restrict {L} (l : L ⊆ Z) : Baton b (h.restrict l) D where
  panel k := g.panel (liftSlot l k)
  hit k := g.hit (liftSlot l k)

def score : h.Staff := fun k => singlePitch (g.panel k).pitch (h.hall k)

def parts (i) (s : h.Seat i) (t u : Tint) :=
  gather (fun _ => ⊥)
    (fun k => (g.panel k).leaf i ((h.hall k).pass i (s k)) t u)

variable {A : Badges}

def tag (x : r.Valid U A) : (plain x).Tickets b h.Seat :=
  fun i s t u => if h.openSeat i s then b.strike r D.H i (g.parts i s t u) A else ⊥

variable {k : ℕ} {N : Stand r.v {k}} {c : Cast {k}} {h : Theater N v}
    (g : Baton b h D)

set_option backward.isDefEq.respectTransparency.types false in
omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] in
lemma tag_single (x : r.Valid U A) (slot : Plays A k) :
    g.tag x = singleFile
      (replay ((g.panel (one k)).word D.H x) (h.hall (one k))) := by
  funext i s t u
  have o : h.openSeat i s ↔ (h.hall (one k)).openSeat i (s (one k)) :=
    ⟨fun e => e _, fun e j => Subsingleton.elim (one k) j ▸ e⟩
  unfold tag singleFile replay
  simp only [o]
  split
  · exact b.strike_local r _ _ fun a ha => gather_eq _ _ (one k) (Finset.mem_singleton.mp
      (slot.le (Finset.mem_image_of_mem _ ha)))
  · rfl

lemma single [U.CI] (pier : Pier.{u} f l) (fc : Forecast r b)
    (run : h.Running f) (x : r.Valid U A) (inside : h.In (plain x))
    (d : (plain x).Dress N c) :
    Spoken D c g.score (g.tag x) := by
  have back := d.backer pier fc inside
  rw [g.tag_single x d.slots]
  exact (g.hit (one k) _ x _ d.slots back.pace back.mint.rich).spoken pier fc run inside d _ rfl

end Baton

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
