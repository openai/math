module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ribbon

/-!
# A slot voice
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

variable {X : Role U r} {b : Audio f C P v}

/-- For playing the ray with active badge a, with vanishing lamp errors.
At other badges, only using base-zero, key-zero tags.
Includes the pitch-book requirement at a. -/
structure SongLine (e : Plays X.A k) (a : Badge)
    (D : Program) (n : ℕ)
    (p : ℕ → BandPitch N) (T : ℕ → X.Line b N) : Prop where
  well (j : ℕ) : PlaysWell D n (p j) (T j)
  book (j : ℕ) : On N U n fun i m => p j i m a ∈ D.scale.book
  low (j : ℕ) (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes,
    Earns e (cheap a t) D.H n (strip r v a D.pay) (T j (cheap a t) (cheap a g))
  high (j : ℕ) (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes,
    Earns e (hot a t g) D.P n (strip r v a D.pay) (T j (cheap a t) (cheap a g))
  lamp (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes, 0 < g →
    ∀ δ > 0, ∀ᶠ j in atTop,
    Lamps e a (hot a t g) D.H D.E n (strip r v a (D.far g)) (T j (cheap a t) (cheap a g)) δ

/-- Passive slot letter at any positive duration. -/
def Drifter (e : Plays X.A k) (a : Badge)
    (D : Program) (n : ℕ) (p : BandPitch N) (T : X.Line b N) : Prop :=
  PlaysWell D n p T ∧ ∃ w : Wax X b N, Still w D.H n (T 0 0) ∧
    ∀ R : ℝ, 0 < R → ∀ h > 0, Burns w e 0 h n (strip r v a R)

end Role

namespace Cleave

open Role

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
  {X : Role U r} {b : Audio f C P v} {s : Cleave X}
  {D : Program} {n : ℕ} {p' : BandPitch N}

/-- A single-slot cleave, with a passive letter on the right. -/
structure Plus (s : Cleave X) (k : ℕ) (a : Badge) : Prop where
  e : Plays X.A k
  x : Plays s.left.A k
  y : Plays s.right.A k
  passive : a ∉ s.right.A

omit [∀ i, Subsingleton (Eval (C i))] in
lemma Cites.active
    {T : s.left.Line b N} {W : s.right.Line b N} {Z' : X.Line b N}
    (c : s.Cites D n T W Z') (g : s.Plus k a)
    (qw : PlaysWell D n p' W) (t d) :
    s.Twines D.H n (T (cheap a t) (cheap a d)) (W 0 0)
      (Z' (cheap a t) (cheap a d)) := by
  have h (t) : ∀ j ∈ s.right.A, cheap a t j = (0 : Tint) j :=
    fun j hj => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj g.passive) _
  unfold Cites at c
  unfold PlaysWell at qw
  unfold Twines
  filter_upwards [c, qw] with i c qw m hm
  have same : W (cheap a t) (cheap a d) i m = W 0 0 i m :=
    (qw m hm).same (h t) (h d)
  rw [c m hm, twine, twine, same]

variable [Serre.Available.{u}] [U.CI]

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] in
lemma Plus.round (pier : Pier.{u} f l) (g : s.Plus k a) (t) :
    s.Round b k (cheap a t) 0 (cheap a t) where
  e := g.e
  x := g.x
  y := g.y
  l := fun _ _ => rfl
  r' := rhyme b pier s.right_active fun _ hj =>
    Eq.symm (Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj g.passive) _)

lemma Plus.sing
    {T : ℕ → s.left.Line b N} {W : ℕ → s.right.Line b N} {Z' : ℕ → X.Line b N}
    {p : ℕ → BandPitch N}
    (pier : Pier.{u} f l)
    (g : s.Plus k a)
    (c : ∀ j, s.Cites D n (T j) (W j) (Z' j))
    (hx : SongLine g.x a D n p T)
    (hy : ∀ j, Drifter g.y a D n (p j) (W j)) :
    SongLine g.e a D n p Z' := by
  have tw (j) := (c j).active g (hy j).1
  have both (t d) : s.Round b k (hot a t d) 0 (hot a t d) := by
    rw [hot, cheap, ← Pi.single_add]
    exact g.round pier _
  refine ⟨fun j => (c j).plays (hx.well j) (hy j).1, hx.book, ?_, ?_, ?_⟩
  · intro j t ht d hd
    obtain ⟨_, sw, burns⟩ := (hy j).2
    exact two_pays (g.round pier _) (tw j t d) D.Hpos.le le_rfl ((hx.well j).rate ..)
      (hx.low j t ht d hd) sw (burns _ D.pay_pos _ D.Hpos)
  · intro j t ht d hd
    obtain ⟨_, sw, burns⟩ := (hy j).2
    exact two_pays (both t d) (tw j t d) D.Hpos.le D.HP ((hx.well j).rate ..)
      (hx.high j t ht d hd) sw (burns _ D.pay_pos _ D.Ppos)
  · intro t ht d hd dp ε hp
    obtain ⟨δ, pos, h⟩ := lamps (n := n) (N := N) (a := a)
      (far := strip r v a (D.far d)) (both t d) D.Hpos.le D.HE ε hp
    filter_upwards [hx.lamp t ht d hd dp δ pos] with j hj
    obtain ⟨_, sw, burns⟩ := (hy j).2
    exact h (burns _ (D.pay_pos.trans_le (D.near hd dp)) _ D.Epos)
      (tw j t d) (((hx.well j).rate ..).stays) sw hj

end Cleave

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
