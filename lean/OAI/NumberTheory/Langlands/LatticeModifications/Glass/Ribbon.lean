module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ballot.BallotBox

/-!
# Quote the tag on a role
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
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Crystal.Singer

namespace Role

variable (X : Role U r) (b : Audio f C P v)

abbrev ReelCell (i) := Tint → Tint → X.Tile b i

def face (pad : ℝ) (i) (t : Tint) :=
  pad^X.A.card * X.cash b t i

/-- Through horizon H, cost scale pad. -/
abbrev Quotes (pad H : ℝ) (i : I) (p : Badge → Pitch) (T : X.ReelCell b i) :=
  Ballot (v.width i * H) X.A (X.face b pad i) p T

variable {X b} {D : Program} {n : ℕ}

/-- Tag family on a single slot. -/
abbrev Line (X : Role U r) (b : Audio f C P v) (N : Plinth r.v k) :=
  Tint → Tint → X.Tag b N

abbrev BandPitch (N : Plinth r.v k) :=
  ∀ i, Pass N i → Badge → Pitch

/-- Quotes eventually on tier passes. -/
def PlaysWell (D : Program) (n : ℕ) (p : BandPitch N) (T : X.Line b N) :=
  On N U n fun i m =>
    X.Quotes b D.pad D.H i (p i m) (fun t x => T t x i m)

variable {p' : BandPitch N} {T : X.Line b N}

lemma PlaysWell.rate (q : PlaysWell D n p' T) (t x) : CoveredRate D.H n (T t x) := by
  let c := D.pad^X.A.card * X.factor t
  refine ⟨max 1 c, le_max_left .., ?_⟩
  unfold PlaysWell at q
  filter_upwards [q] with i hi m hm
  refine ⟨(hi m hm).killed t x, ((hi m hm).budget t x ?_).trans ?_⟩
  · exact mul_nonneg (pow_nonneg (one_pos.trans D.pad_gt).le _) (cash_pos ..).le
  · rw [face, X.cash_scale b t, mul_comm (X.cash ..), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 c) (cash_pos ..).le

end Role

namespace Cleave

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]

open Role

variable {X : Role U r} {s : Cleave X} {b : Audio f C P v}

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] in
lemma face (s : Cleave X) (b : Audio f C P v) (pad) (i) (t) :
    X.face b pad i t = s.left.face b pad i t * s.right.face b pad i t := by
  have he : X.A.card = s.left.A.card + s.right.A.card :=
    (congrArg Finset.card s.cat.eq.symm).trans (Finset.card_union_of_disjoint s.cat.disj)
  unfold Role.face
  rw [X.cash_scale b t, s.left.cash_scale b t, s.right.cash_scale b t]
  rw [show X.cash b 0 i = _ from s.buck b i, s.factor, he, pow_add]
  unfold Role.buck
  ring

lemma quote {H pad : ℝ} {i : I} {p : Badge → Pitch}
    {T : s.left.ReelCell b i} {W : s.right.ReelCell b i} {Z' : X.ReelCell b i}
    (h : ∀ t x, Z' t x = s.chime b H (T t x) (W t x))
    (qa : s.left.Quotes b pad H i p T) (qb : s.right.Quotes b pad H i p W) :
    X.Quotes b pad H i p Z' := by
  unfold Quotes
  rw [funext (s.face b pad i), funext (fun t => funext (h t)), ← s.cat.eq]
  exact Ballot.pair (v.W_pos i).le _ s.cat.disj qa qb

/-- Combine two lines, up to equality on tier passes. -/
def Cites (s : Cleave X) (D : Program) (n : ℕ)
    (T : s.left.Line b N) (W : s.right.Line b N) (Z' : X.Line b N) :=
  On N U n fun i m => ∀ t x, Z' t x i m = s.twine D.H (T t x) (W t x) i m

lemma Cites.plays {D : Program} {n : ℕ} {p : BandPitch N}
    {T : s.left.Line b N} {W : s.right.Line b N} {Z' : X.Line b N}
    (c : s.Cites D n T W Z') (qa : PlaysWell D n p T) (qb : PlaysWell D n p W) :
    PlaysWell D n p Z' := by
  unfold Cites at c
  unfold PlaysWell at *
  filter_upwards [c, qa, qb] with i h qa qb m hm
  exact quote (h m hm) (qa m hm) (qb m hm)

end Cleave

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
