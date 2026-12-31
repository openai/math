module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Blocks
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut

/-!
# Resolution by rotations and exchanges, and the largeness threshold

Conditions at a limiting quake.

* `Resolved`: we can reach an aligned order as in `esc:aligned`.
* `Halo`: moreover, we can arrange for the tags at alignment to be
  residual in the active block and p−[τ] in the passive one (where
  v(τ) = log p); likewise p−[τ] on auxiliaries.

These conditions don't by themselves say the starting quake is open or
standard. No clock data on intermediate quakes.

`Strong` is a deliberately oversized threshold on p for escape and torus
arguments of Paper 4, allowed by the statement as p is sufficiently large
depending on the fixed leg parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]

/-- Size for escape thresholds. -/
def spanCost (S : FieldSetup F) : ℕ :=
  512 + S.n + Fintype.card S.Leg + S.clock.totalDim + Nat.card S.Emb + S.aux.m

def Strong (S : FieldSetup F) (p : Nat.Primes) : Prop :=
  S.spanCost ^ 64 < p.val

/-- Standard tag at normalized depth. -/
def FullTag {p : Nat.Primes} (β : StringTag p) : Prop :=
  ∃ τ hτ, β = Tag.standard p τ hτ ∧ ‖τ‖ = (p.val : ℝ)⁻¹

namespace Scope.Quake

variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

/-- Orders suitable for recutting from one side to the other. -/
def Open (q : l.Quake) : Prop :=
  q.shape.Ordinary ∨ ∃ i j, q.shape.Adjacent i j ∧
    ¬ Associated (q.tag (.inl i)).α (q.tag (.inl j)).α

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
/-- Reachability by rotations or wall moves, including rotations in inverse
direction. Other than the switch step, only the selected sides matter. -/
inductive Reaches : l.Quake → Bool → l.Quake → Bool → Prop where
  | same : Same q s r t → Reaches q s r t
  | switch : Open q → Reaches q s q t
  | rotate : Rotate i q s r t → Reaches q s r t
  | symm : Reaches q s r t → Reaches r t q s
  | trans : Reaches q s r t → Reaches r t k u → Reaches q s k u

variable (q : l.Quake)

/-- Geometric alignment. -/
structure Arranged (s : Bool) (J : S.Leg → Bool) (m : S.Emb → ℕ) : Prop where
  grouped : (q.arr s).Grouped J
  blocks : (q.arr s).Blocks J m
  pos : ∀ e, 0 < m e
  inv : ∀ e, m (l.perm e) = m e

/-- Tag alignment. -/
structure Lit (J : S.Leg → Bool) (β : StringTag p) : Prop where
  full : FullTag β
  leg : ∀ i, q.tag (.inl i) = if J i then Tag.residual p _ else β
  aux : ∀ i, q.tag (.inr i) = β

/-- Can arrange the blocks. -/
def Resolved : Prop :=
  ∃ r t J m, Reaches q false r t ∧ r.Arranged t J m

/-- Can arrange the blocks and tags simultaneously. -/
def Halo : Prop :=
  ∃ r t J m β, Reaches q false r t ∧ r.Arranged t J m ∧ r.Lit J β

lemma Reaches.refl (s) : Reaches q s q s := .same ⟨rfl,rfl,rfl⟩

lemma Halo.resolved {q} : Halo (l:=l) q → Resolved q
  | ⟨_,_,_,_,_,e,h,_⟩ => ⟨_,_,_,_,e,h⟩

end Scope.Quake
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
