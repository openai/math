module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio.Ensemble

/-!
# An instrument for all the words on a slot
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

open Role Crystal.Singer

/-- Letter assignment and pitch. -/
structure Panel (b : Audio f C P v) (N : Plinth r.v k) where
  leaf (i) (m : Pass N i) (t g : Tint) (j : Badge) : b.Pad r {j} i
  pitch : BandPitch N

variable {b : Audio f C P v}

def Panel.word (p : Panel b N) (H : ℝ) {A : Badges} (x : r.Valid U A) :
    (plain x).Line b N :=
  fun t g i m => b.strike r H i (p.leaf i m t g) A

def Agrees (p : Panel b N) (D : Program) (n : ℕ)
    {A : Badges} {x : r.Valid U A} (T : (plain x).Line b N) :=
  On N U n fun i m => ∀ t g, p.word D.H x t g i m = T t g i m

structure Harpsichord (b : Audio f C P v) (N : Plinth r.v k) (D : Program) (n : ℕ) where
  panels : ℕ → Panel b N
  reads (a : Badge) (x : r.Valid U {a}) : Plays {a} k →
    ∃ l : Lyric (plain x) b N D n a,
      ∀ j i m,
        (panels j).pitch i m a = l.pitch j i m ∧
        ∀ t g, (panels j).leaf i m t g a = l.line j t g i m

variable [Serre.Available.{u}] [U.CI]

lemma mkHarp (pier : Pier.{u} f l) (b : Audio f C P v)
    (N : Plinth r.v k) (D : Program) (n : ℕ) :
    Nonempty (Harpsichord b N D n) := by
  classical
  let ok a := r.Valid U {a} ∧ Plays {a} k
  let song a (h : ok a) : Lyric (plain h.1) b N D n a :=
    (sings pier rfl h.2 (plain_active _) D n).some
  let panel j : Panel b N := {
    pitch := fun i m a => if h : ok a then (song a h).pitch j i m else stillPitch
    leaf := fun i m t g a => if h : ok a then (song a h).line j t g i m else ⊥
  }
  refine ⟨panel, fun a x e => ?_⟩
  have h : ok a := ⟨x, e⟩
  exact ⟨song a h, fun _ _ _ => ⟨dite_eq_left h, fun _ _ => dite_eq_left h⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio
