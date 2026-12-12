module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.SpectatorStates
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedCompletion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ReplicaEmbeddings

/-!
# Literal spectator stabilization

`Portrait` of this phenomenon: completing over spectator trays,
then taking finite-permutation fixed states, gives a system one
can identify as-is, with *no supply left*. In particular giving
the same states even restricting to late spectators; exchanging
equivalent pieces of spectators is harmless too (indeed spectator
registers in the formulas are just in their background states).

Two settings. Already saturated, or after replication:

* In a saturated system one simply gets the same system back.
* Suppose starting with pre-replica X, embedded in saturated Y.
  Have a stock of spectator blocks in X; include them all at
  all possible birth levels. Replicate X and do spectator
  stabilization. Result: exactly the replicas of the PreLoft
  (`Chute`), a certain system in between X and Y.
  This description works even if not every register has
  an available spectator block.

`Spectators` is the packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit

variable {R D : Type 1} [GateSystem R]

variable [Coherent R]

section

variable
  (X : R → Type 1) [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X]
  (Y : R → Type 1) [∀ A, MetricSpace (Y A)] [Wires Y] [IsometricGates Y]

variable {X Y}

/-- Registers represented by classes after stabilization.
`f` sends from X into Y; Y will be exactly the supported states,
represented inside the completion. -/
structure Portrait (S : Stock X D) (f : WireEmbedding X Y) (I : D → Type 1) : Prop where
  -- Wider stages; including the operations. These for any supply,
  -- useful e.g. for points obtained using some slots.
  fixtures (J : D → Type 1) (A : R) : Fixtures (S.along f) J A
  patch {J} {A} (m : Layout S.reg J A) :
    f.send (m.patch S.pad) = m.patch (S.along f).pad

  -- Completion from *original* stages.
  completion (A : R) : Fixture S (S.arrive (A := A) (I := I) f)
  access : (S.along f).Access f.send I

  -- Fixed states are exactly the wider base.
  supported {A} (x : (S.along f).Stack I A) :
    (S.along f).Fixed x ↔ x ∈ Set.range ((S.along f).base I)
  fresh {J K} {a b : Rename J K} (dis : Separate a b)
      {A} (x : (S.along f).Stack J A) (i : Rename J I) :
    ((S.along f).move a x = (S.along f).move b x) ↔
      (S.along f).Fixed ((S.along f).move i x)
  spare : ∃ a b : Rename I I, Separate a b

  compat [∀ A, Space (Y A)] [∀ A, WSpace (Y A)] [PreservesInterpolation Y] (A : R) :
    WMap ((S.along f).base I (A := A)) ∧
    (∀ t : Tray S.reg I, WMap ((S.along f).put (A := A) t))

end

open Reel Filter

namespace Stock

/-- In the replica world, allow reels eventually in the mask. -/
def reels (M : Mask R) : Mask (Reel R) where
  ok A := ∀ᶠ n in atTop, M.ok (A.obj n)
  unit := Eventually.of_forall (fun _ => M.unit)
  pair := fun ha hb => (ha.and hb).mono fun _ h => M.pair h.1 h.2

variable
  {X : R → Type 1} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X] [Nice X]
  [∀ A, Nonempty (X A)]
  (S : Stock X D) {E : Type 1}
  (P : Stock (Rep X) E)

omit [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)] in
lemma stage {A : Reel R} {n : ℕ} (a : A.birth ≤ n) :
    (reels S.allows).ok A ↔ S.allows.ok (A.obj n) := by
  have later {m} (h : n ≤ m) : S.allows.ok (A.obj m) ↔ S.allows.ok (A.obj n) := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      apply Iff.trans _ ih
      exact ⟨fun hm => S.allows_left (S.allows_gate (invG (A.next (a.trans h))) hm),
        fun hm => S.allows_gate (A.next (a.trans h)) (S.allows.pair hm hm)⟩
  refine ⟨fun h => ?_, fun h => (eventually_ge_atTop n).mono fun _ e => (later e).mpr h⟩
  obtain ⟨_,e,hm⟩ := ((eventually_ge_atTop n).and h).exists
  exact (later e).mp hm

def literal (d : D) (e : E) : Prop :=
  ∃ h : S.reg d = (P.reg e).obj (P.reg e).birth,
    Reel.put le_rfl (h ▸ S.pad d) = P.pad e

def isBlock (d : D) (e : E) : Prop :=
  ∃ g : S.reg d ⇝ (P.reg e).obj (P.reg e).birth,
    Reel.put le_rfl (run g (S.pad d)) = P.pad e

lemma literal_isBlock {d e} : S.literal P d e → S.isBlock P d e := by
  have aux {A B : R} (x : X A) (h : A = B) :
      ∃ g : A ⇝ B, run g x = (h ▸ x) := by
    cases h
    exact ⟨_,run_id x⟩
  rintro ⟨h,k⟩
  obtain ⟨g,p⟩ := aux (S.pad d) h
  exact ⟨g,by rwa [p]⟩

/-- Stock for replicas. Includes the prescribed blocks
at all levels (and can include more). -/
structure SpectatorStock : Prop where
  birth_ok (e) : S.allows.ok ((P.reg e).obj (P.reg e).birth)
  births (n : ℕ) (d : D) : ∃ e, (P.reg e).birth = n ∧ S.isBlock P d e

def Abundant (I : E → Type 1) : Prop :=
  Plenty I ∧ ∃ k : ℕ, ∀ e, k ≤ (P.reg e).birth → Infinite (I e)

/-- One label per (block,birth). -/
structure Canonical (Q : Stock (Rep X) (D × ℕ)) : Prop where
  birth (d : D × ℕ) : (Q.reg d).birth = d.2
  block (d) : S.literal Q d.1 d

/-- Restricting to slots born after a cutoff. -/
abbrev trim (I : E → Type 1) (k : ℕ) (e : E) :=
  { _i : I e // k ≤ (P.reg e).birth }

abbrev trimIn (I : E → Type 1) (k : ℕ) : Rename (P.trim I k) I :=
  fun _ => ⟨Subtype.val,Subtype.val_injective⟩

variable
  {Y : R → Type 1} [∀ A, MetricSpace (Y A)] [Wires Y] [IsometricGates Y] [Nice Y]
  [∀ A, Space (Y A)] [∀ A, Nonempty (Y A)] [∀ A, Space (X A)]

/-- PreLoft stabilizes replicas, with local saturation on spectator registers. -/
structure Stabilizes (f : WireEmbedding X Y) : Prop where
  covered : Covered (Rep (S.PreLoft f)) (reels S.allows)
  stage_covered : Covered (S.PreLoft f) S.allows
  slots {E : Type 1} (P : Stock (Rep X) E)
      (h : S.SpectatorStock P) (e : E) : (reels S.allows).ok (P.reg e)
  replica {E : Type 1} (P : Stock (Rep X) E)
      (h : S.SpectatorStock P) (I) (a : P.Abundant I) :
    Portrait P (S.enter f).reel I

end Stock

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit Reel

class Spectators : Prop where
  from_sat {R : Type 1} [GateSystem R] [Coherent R]
      {X : R → Type 1} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X]
      [∀ A, CompleteSpace (X A)] [Saturated X]
      {D : Type 1} (S : Stock X D) (I) (h : Plenty I) :
    Portrait S (WireEmbedding.refl X) I
  stabilize {R : Type 1} [GateSystem R] [Coherent R]
      {X : R → Type 1} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X] [Nice X]
      [∀ A, Space (X A)] [∀ A, Nonempty (X A)]
      {Y : R → Type 1} [∀ A, MetricSpace (Y A)] [Wires Y] [IsometricGates Y] [Nice Y]
      [∀ A, Space (Y A)] [∀ A, Nonempty (Y A)] [∀ A, CompleteSpace (Y A)]
      [Saturated Y] {D : Type 1} (S : Stock X D) (f : WireEmbedding X Y) :
    S.Stabilizes f
  canonical {R : Type 1} [GateSystem R] [Coherent R]
      {X : R → Type 1} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X] [Nice X]
      [∀ A, Nonempty (X A)] {D : Type 1} (S : Stock X D) :
    (∃ Q, S.Canonical Q) ∧
    (∀ Q, S.Canonical Q → S.SpectatorStock Q)

variable
  {R : Type 1} [GateSystem R] [Coherent R]
  {X : R → Type 1} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X] [Nice X]
  [∀ A, Nonempty (X A)] {D : Type 1}

lemma Stock.trims (S : Stock (Rep X) D) (I : D → Type 1) [∀ d, Infinite (I d)] (k : ℕ) :
    S.Abundant I ∧ S.Abundant (S.trim I k) := by
  have h (d) (b : k ≤ (S.reg d).birth) : Infinite (S.trim I k d) :=
    Infinite.of_injective (fun i : I d => (⟨i,b⟩ : S.trim I k d))
      (fun _ _ e => congrArg Subtype.val e)
  exact ⟨⟨plenty I, 0, fun _ _ => inferInstance⟩, fun d i => h d i.2, k, h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
