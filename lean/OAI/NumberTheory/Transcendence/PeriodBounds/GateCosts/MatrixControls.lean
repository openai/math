module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Paths
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.UnitaryControls

/-!
# Matrix controls via translation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

namespace HodgeEstimate

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
variable {n m : ℕ} {X : Type} [Alphabet X] [AddCommGroup X]

abbrev joint (U V : Track F) : Track F := fun j => U j ◇ V j

abbrev Score (U V : Track F) :=
  ∀ j i, U j i → ComplexGL (V j i)

def play {U V : Track F} : Score U V →* FourierGates (joint U V) where
  toFun g j := Tube.blocks (g j)
  map_one' := funext₂ fun _ _ => map_one block
  map_mul' g h := funext₂ fun j i => map_mul block (g j i) (h j i)

abbrev Free {U : Track F} (a : Cart m U) (x : F.room a.reel) (g) := a.Deal x g 0

local notation "P" => Page F n X

def add (F : ThermalInput) (n : ℕ) (X : Type) [Alphabet X] [AddCommGroup X] (i : F.ι) :
    Equiv.Perm ((F.page n X ◇ F.page n X) i) where
  toFun z := (z.1, fun s => z.2 s + z.1 s)
  invFun z := (z.1, fun s => z.2 s - z.1 s)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

def plus : FourierGates (joint P P) := fun _ i => perm (add F n X i)

structure Hosts (a b : Cart m P) (x : F.room a.reel) (y : F.room b.reel) (l : ℝ) : Prop where
  tap : TapUp b y l
  harmony : Free (a.pair b) (x ⊠ y) plus

structure MatrixControl (a b : Cart m P) (x : F.room a.reel) (y : F.room b.reel) (l : ℝ) :
    Prop where
  rows {T : Track F} (c : Cart m T) (q) (i : Ice c q l)
    (g : Score P T) (h : ∀ j k v, Uni (g j k v)) :
    let d := (a.pair b).pair c
    let t := (x ⊠ y) ⊠ q
    let p : FourierGates (joint (joint P P) T) := plus.both 1
    let v := play (U := joint P P) (V := T) (fun j k z => g j k z.2)
    let w := play (U := joint P P) (V := T) (fun j k z => g j k (add F n X k z).2)
    Free d t v ∧ Free d t p ∧ Free d t w ∧ p⁻¹*v*p = w
  solo {T : Track F} (c : Cart m T) (q) (i : Ice c q l)
    (s : ∀ (_ : F.J) (k : F.ι), Site F n k)
    (g : ∀ j k, X → ComplexGL (T j k)) (h : ∀ j k v, IsSpecialUnitary (g j k v)) :
    Free (a.pair c) (x ⊠ q) (play (fun j k z => g j k (z (s j k))))
  joint_slots (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (c : Cart m (Page F n Q)) (q) (i : Ice c q l)
    (g : ∀ (_ : F.J) (k : F.ι), Site F n k → X → X → ComplexGL Q)
    (h : ∀ j k s v w, IsSpecialUnitary (g j k s v w)) :
    Free ((a.pair b).pair c) ((x ⊠ y) ⊠ q)
      (play fun j k z => spread F n k fun s => g j k s (z.1 s) (z.2 s))
  slots (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (c : Cart m (Page F n Q)) (q) (i : Ice c q l)
    (g : ∀ (_ : F.J) (k : F.ι), Site F n k → X → ComplexGL Q)
    (h : ∀ j k s v, IsSpecialUnitary (g j k s v)) :
    Free (a.pair c) (x ⊠ q)
      (play fun j k z => spread F n k fun s => g j k s (z s))

structure Conduct (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ) (X : Type) [Alphabet X] [AddCommGroup X] : Prop where
  basic (x : F.A X) (l) (h : Arena.Lower l x) :
    Hosts (black F n X) (black F n X) (F.R.embed x) (F.beam X l) l
  transport {m m' : ℕ} (a b : Cart m (Page F n X)) (a' b' : Cart m' (Page F n X))
    (x y l) (h : Hosts a b x y l)
    (g : a.Port ⇝ a'.Port) (k : b.Port ⇝ b'.Port)
    (hg : ∀ j, a.board j ⨟ F.hatch g j = a'.board j)
    (hk : ∀ j, b.board j ⨟ F.hatch k j = b'.board j) :
    Hosts a' b' (Reel.perform a.birth a'.birth g x) (Reel.perform b.birth b'.birth k y) l
  run {m : ℕ} (a b : Cart m (Page F n X)) (x y l) (h : Hosts a b x y l) :
    MatrixControl a b x y l

end HodgeEstimate

def JointTest : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ) (X : Type) [Alphabet X] [AddCommGroup X],
      HodgeEstimate.Conduct F n X

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
