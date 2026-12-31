module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Reserve

/-!
# Lamp at the keeper rate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space GD Wall Campaign Sampling

namespace Crown

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} {k : Crown D} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
  {c : Census}

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

def Lit (k : Crown D) : Prop :=
  ∀ {z} (fit : D.Fits z) (X : D.Rig),
    Ordnance.Keeper (D.stamp.active g g.base D.floor z fit) (k.cal fit X)
      (k.crop X) priceWeight

namespace Lit

variable (h : k.Lit) {z} (fit : D.Fits z) (X : D.Rig)
include h fit

lemma proper : (k.lamp X z).Proper where
  depth_pos := D.stamp.positive
  honest := (h fit X).honest
  dim := (h fit X).dim
  positive := (h fit X).positive
  touch := (k.cal fit X).post
  regular := (h fit X).regular
  lc := (k.cal fit X).locally
  steady pass := by
    have : Nonempty (l.setting B).Stone := ⟨(l.setting B).plaques.diagram Classical.ofNonempty⟩
    exact Model.accepts_steady (h fit X).regular pass
  trap pass := Model.accepts_trap (h fit X).booklet pass
  all J w ε he := by
    obtain ⟨T,r,b,e⟩ := (h fit X).all_sale w he
    exact ⟨T,⟨r,b⟩,e⟩
  sel pass d e J eligible m ε hm he := by
    obtain ⟨T,r,b,u⟩ := (h fit X).sel_sale pass d e J eligible hm he
    exact ⟨T,⟨r,b⟩,u⟩

lemma long : (k.lamp X z).Long where
  long J w ε he := by
    obtain ⟨T,r,b,u⟩ := (h fit X).long_sale w he
    exact ⟨T,⟨r,b⟩,u⟩

end Lit
end Crown

lemma Census.shines {c : Census}
    (h : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
      {D : Diadem g} {k : Crown D}, c.accept k → k.Lit) : c.Shines where
  proper hk _ fit := Crown.Lit.proper (h hk) fit
  long hk _ fit := Crown.Lit.long (h hk) fit

end OAI.NumberTheory.Langlands.LatticeModifications
