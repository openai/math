module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage

/-!
# Compact tiers of poses

For bookkeeping we keep the growth restriction on poses separate
from the offset condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

namespace FieldSetup
def levels (S : FieldSetup F) : CompactExhaustion (AutoSpace S.n F) :=
  CompactExhaustion.choice _

namespace Scope.Quake

variable {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

structure Pair.Tier (x : q.Pair) (n : ℕ) : Prop where
  label : x.label ∈ S.levels n
  bound (s : Bool) : (x.string s).Bounded n

lemma Pair.Tier.mono {x : q.Pair} {n m : ℕ} (h : x.Tier n) (hn : n ≤ m) :
    x.Tier m :=
  ⟨S.levels.subset hn h.label, fun s => (h.bound s).weaken (by exact_mod_cast hn)⟩

lemma Pair.eventually_tier (x : q.Pair) : ∀ᶠ n in atTop, x.Tier n := by
  obtain ⟨k,hk⟩ := S.levels.exists_mem x.label
  have hb : ∀ᶠ n : ℕ in atTop, ∀ s, (x.string s).Bounded n := by
    rw [eventually_all]
    intro s
    obtain ⟨m,hm⟩ := (x.string s).exists_bounded
    filter_upwards [eventually_ge_atTop m.toNat] with n hn
    exact hm.weaken (by omega)
  filter_upwards [eventually_ge_atTop k,hb]
  exact fun _ hn h => ⟨S.levels.subset hn hk,h⟩

end Scope.Quake

end FieldSetup

variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Venue.Pose

variable {Z Z' : Finset ℕ} {v : Venue l y} {P : v.Pose Z}

/-- Compact-piece constraint on every slot. -/
def Tier (P : v.Pose Z) (n : ℕ) : Prop := ∀ z, (P.pair z).Tier n

lemma Tier.mono {n m : ℕ} (h : P.Tier n) (hn : n ≤ m) :
    P.Tier m := fun z => (h z).mono hn

lemma eventually_tier (P : v.Pose Z) : ∀ᶠ n in atTop, P.Tier n :=
  eventually_all.mpr (fun z => (P.pair z).eventually_tier)

lemma Tier.restrict {n : ℕ} (h : P.Tier n) (hZ : Z' ⊆ Z) :
    (P.restrict hZ).Tier n := fun _ => h _

/-- Offset constraint on a basic word. -/
def Inside (P : v.Pose Z) (x : Badge → Chip) (m : Badge → Micro) (A : Badges) :
    Prop := ∀ b ∈ A, P.offset b ∈ (S.chartAt (x b).style).cube ((x b).side (m b))

lemma Inside.mono {x m} {A B : Badges} (h : P.Inside x m A) (hB : B ⊆ A) :
    P.Inside x m B :=
  fun _ hb => h _ (hB hb)

lemma Inside.restrict {x m} {A : Badges} (h : P.Inside x m A) (hZ : Z' ⊆ Z) :
    (P.restrict hZ).Inside x m A := h

end Venue.Pose

namespace Station

variable {I : Type*} (r : Station I l y) (A : Badges)

abbrev poses (i : I) := (r.v i).Pose A.slots

structure Allows (n : ℕ) (i : I) (P : r.poses A i) : Prop where
  tier : P.Tier n
  inside : P.Inside r.x (r.micro i) A

lemma Allows.mono {r : Station I l y} {A : Badges} {n m : ℕ} {i} {P}
    (h : r.Allows A n i P) (hn : n ≤ m) : r.Allows A m i P :=
  ⟨h.tier.mono hn,h.inside⟩

end Station

end OAI.NumberTheory.Langlands.LatticeModifications
