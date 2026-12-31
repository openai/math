module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Singer
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Snip
public import OAI.NumberTheory.Langlands.LatticeModifications.Organ
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Rebook
import OAI.NumberTheory.Langlands.LatticeModifications.LibraryValid

/-!
# Combining all words coherently
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio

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

variable (r : Station I l y) (b : Audio f C P v)

def scorebook (i) : Book (FB (C i)) Badge :=
  rebook (fun A => r.word A i) (fun h => r.cat_word h i)
    ((b.q i).rep.lib (S.chassis.brocade R r.x (r.lens i).layer P))

lemma valid_scorebook (i) (A) : (b.scorebook r i).Valid A :=
  revalid _ _ _ (KitRep.valid _ _) _

abbrev Pad (A) (i) :=
  Sb (win (v.W i) ((b.scorebook r i).v A))

/-- Press at one station index with an assignment to each letter. -/
def strike (H : ℝ) (i) (x : ∀ a, b.Pad r {a} i) (A) : b.Pad r A i :=
  (b.scorebook r i).keys (b.valid_scorebook r i) (v.width i * H) x A

lemma strike_local (H i) {x y : ∀ a, b.Pad r {a} i} {A}
    (e : ∀ a ∈ A, x a = y a) :
    b.strike r H i x A = b.strike r H i y A :=
  Book.keys_local _ _ e

lemma strike_atom {H i} {x : ∀ a, b.Pad r {a} i} {a}
    (hi : Killed (v.width i * H) (x a).obj) :
    b.strike r H i x {a} = x a :=
  Book.keys_one _ _ _ hi

lemma glue (i) {A B G} (h : CatWords A B G) :
    (b.scorebook r i).mul A B G = (r.bundleMerge (b.q i) P h i).hom :=
  KitRep.lib_mul _ _ (r.cat_word h i)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

lemma strike_cat {H i} (hp : 0 ≤ H) (hw : v.width i * H ≤ v.W i)
    (x : ∀ a, b.Pad r {a} i) {A B G : Badges} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : CatWords A B G) :
    b.strike r H i x G =
      enamel (r.bundleMerge (b.q i) P h i) (v.width i * H)
        (b.strike r H i x A) (b.strike r H i x B) := by
  refine (Book.keys_pair _ x (mul_nonneg (v.width_pos i).le hp) hw ha hb h).trans ?_
  rw [b.glue r i h]; rfl

open Role

lemma strike_split {H i} (hp : 0 ≤ H) (hw : v.width i * H ≤ v.W i)
    (x : ∀ a, b.Pad r {a} i) {A : Badges} {v' : r.Valid U A}
    (s : Cleave (plain v')) (ha : s.left.A.Nonempty) (hb : s.right.A.Nonempty) :
    b.strike r H i x A =
      s.chime b H (b.strike r H i x s.left.A) (b.strike r H i x s.right.A) :=
  b.strike_cat r hp hw x ha hb s.cat

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio
