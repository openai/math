module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.ToriPin
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-!
# Ledger forms and fitting pairs of visits

* `Maple`: recipe for CM ledgers, over a fixed assignment of packet legs.
* `Rigging`: visit; one geometry with varying motion and fold data.
  Reads a ledger via the pose at a corresponding label (compact-displacement
  normalization). The rigging is pre-angle data; no disk tags are included.
* `Shares`: transfer criterion underlying the palette and edge-fit
  constructions. Essentially you can approximate target labels by
  such ledger labels which stay in compact ranges across the edge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Tori Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]

abbrev Ink (S : FieldSetup F) := MGL S.n (Adele F)

def Writable (S : FieldSetup F) (B : Finset Nat.Primes) (h : S.Ink) : Prop :=
  ∀ v : FinPlace F, v.p ∉ B → eval v.toPlace h ∈ diag.range

structure Maple (S : FieldSetup F) (J : Type) where
  step : S.Leg → Step S.n S.Emb
  packet : S.Leg → Option J

variable {S : FieldSetup F} {J : Type} {p q : Nat.Primes} {l : S.Scope p} {m : S.Scope q}

namespace Maple

variable (M : S.Maple J)

abbrev active (j : S.Leg) := (M.packet j).isSome
abbrev η (j : S.Leg) := (M.step j).eta (M.active j)

def ink (h : S.Ink) : S.Ledger J := ⟨M.step,M.η,M.packet,h⟩

structure OK : Prop where
  rank : ∀ j, (M.step j).rank = 1
  used : ∀ a, ∃ j, M.packet j = some a
  zero : ∑ j, M.η j = 0

lemma ok_ink (ho : M.OK) {h : S.Ink} {B} (hh : S.Writable B h) : (M.ink h).OK B :=
  ⟨fun j => Step.matches_eta (ho.rank j) _,ho.zero,ho.used,hh⟩

end Maple

namespace Scope

structure Rigging (l : S.Scope p) (J : Type) (I : Type*) where
  nest : l.Nest
  x : I → J → Idele S.E
  k : I → S.Leg → ℤ

namespace Rigging

variable {I : Type*} (r : l.Rigging J I) (M : S.Maple J) (i : I)

abbrev stop (s : Bool) : l.Stop J := ⟨r.x i,r.k i,r.nest.shape,s⟩

structure Reads : Prop where
  active : r.nest.active = M.active
  step : ∀ j, r.nest.shape.step j = (M.step j).map (l.perm ^ r.k i j)

lemma reads (hr : r.Reads M i) (s h) : (M.ink h).reads (r.stop i s) :=
  hr.step

abbrev assigned := (M.ink 1).assign 1 (r.x i)
abbrev D := disp M.η l.perm (r.k i)

/-- Change of marking needed from the literal Ledger call's label. -/
def retune := r.nest.D - r.D M i

def multiplier :=
  l.gems (r.retune M i) * translate M.η (r.assigned M i)

/-- Label for realizing a ledger call up to remarking. -/
def label (h : S.Ink) := toAuto (diag (r.multiplier M i) * h)

lemma c_eq (hr : r.Reads M i) : r.nest.c = fold M.η l.perm (r.k i) := by
  funext j
  change (r.nest.shape.step j).eta (r.nest.active j) = _
  rw [hr.active,hr.step,Step.eta_map]
  rfl

lemma goodD (hr : r.Reads M i) (ho : M.OK) : GoodD l.perm r.nest.c (r.D M i) := by
  have g := (GoodD.zero l.perm _ ho.zero).fold (r.k i)
  rw [zero_add] at g
  rwa [r.c_eq M i hr]

lemma invariant (hr : r.Reads M i) (ho : M.OK) (hn : r.nest.Ready) :
    Tori.shift l.perm (r.retune M i) = r.retune M i := by
  rw [retune,map_sub,hn.degree,r.goodD M i hr ho,add_sub_add_right_eq_sub]

end Rigging
end Scope

namespace Maple

variable {I : Type*}

/-- Along this edge from source to target, testing can be transferred:
at target any label in a compact tier is achieved up to noise and arbitrarily
small marking change by ledgers which are also realized at source in compact
tier. No angles yet. -/
def Shares (M : S.Maple J) (B : Finset Nat.Primes) (u : Filter I)
    (s : l.Rigging J I) (t : m.Rigging J I) : Prop :=
  ∀ K : Set (AutoSpace S.n F), IsCompact K →
    ∃ K', IsCompact K' ∧ ∀ᶠ i in u, ∀ d ∈ K, ∀ U ∈ 𝓝 (1 : m.J),
      ∃ h, S.Writable B h ∧ s.label M i h ∈ K' ∧
      ∃ j ∈ U, ∃ v, t.label M i h = m.view d (1,j,v)
