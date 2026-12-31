module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack
public import OAI.NumberTheory.Langlands.RankLip

/-!
# Beams

Maps of screens, e.g. restriction to a subwindow, grading, specialization
to a lens, single reduction. Monotone (not necessarily exact), rank-Lipschitz
and compatible with static and fresh factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

structure Beam {S : Static} (X Y : Screen S) where
  cut {A} : X.Cut A → Y.Cut A
  monotone {A} : Monotone (@cut A)
  bound (A) : ∃ c, 0 ≤ c ∧ RankBound (@cut A) c
  cut_push {A B} (f : Port A B) (x : X.Cut A) : cut (X.push f x) = Y.push f (cut x)
  cut_st {A} (d : S.Cut A) : cut (X.st d) = Y.st d
  cut_box {A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (x : X.Cut A) (d : S.Cut B) :
    cut (X.push f x ⊓ X.push g (X.st d)) = Y.push f (cut x) ⊓ Y.push g (Y.st d)
  cut_hull {A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (x : X.Cut A) (d : S.Cut B) :
    cut (X.push f x ⊔ X.push g (X.st d)) = Y.push f (cut x) ⊔ Y.push g (Y.st d)

namespace Beam

variable {S : Static} {X Y Z : Screen S} (f : Beam X Y) (A : Alphabet)

@[ext] theorem ext {f g : Beam X Y} (h : ∀ {A} (x : X.Cut A), f.cut x = g.cut x) : f = g := by
  have : @f.cut = @g.cut := funext fun _ => funext h
  cases f; cases g; cases this; rfl

attribute [simp] cut_push cut_st

@[simp] theorem cut_bot : f.cut (⊥ : X.Cut A) = ⊥ := by
  rw [← X.st_bot, cut_st, Y.st_bot]

@[simp] theorem cut_top : f.cut (⊤ : X.Cut A) = ⊤ := by
  rw [← X.st_top, cut_st, Y.st_top]

/-- Packaged at one label. -/
def lip : RankLip (X.Cut A) (Y.Cut A) :=
  ⟨f.cut, f.monotone, f.cut_bot A, f.cut_top A, f.bound A⟩

variable {A}

@[simp] theorem lip_apply (x : X.Cut A) : f.lip A x = f.cut x := rfl

/-- Intersection gain. -/
def gain (x y : X.Cut A) : ℝ :=
  rk (f.cut x ⊓ f.cut y) - rk (f.cut (x ⊓ y))

theorem gain_nonneg (x y : X.Cut A) : 0 ≤ f.gain x y :=
  (f.lip A).gain_nonneg x y

def Mod : Prop := ∀ A, (f.lip A).Mod

def Exact : Prop := ∀ A, (f.lip A).Exact

theorem Exact.mod {f : Beam X Y} (h : f.Exact) : f.Mod :=
  fun A => (h A).mod

theorem Exact.inf {f : Beam X Y} (h : f.Exact) (x y : X.Cut A) :
    f.cut (x ⊓ y) = f.cut x ⊓ f.cut y := (h A).inf x y

theorem Exact.sup {f : Beam X Y} (h : f.Exact) (x y : X.Cut A) :
    f.cut (x ⊔ y) = f.cut x ⊔ f.cut y := (h A).sup x y

def id (X : Screen S) : Beam X X where
  cut x := x
  monotone {_} := monotone_id
  bound A := (RankLip.id (X.Cut A)).bound
  cut_push _ _ := rfl
  cut_st _ := rfl
  cut_box _ _ _ := rfl
  cut_hull _ _ _ := rfl

@[simp] theorem cut_id (x : X.Cut A) : (id X).cut x = x := rfl

def comp (g : Beam Y Z) (f : Beam X Y) : Beam X Z where
  cut x := g.cut (f.cut x)
  monotone {_} := g.monotone.comp f.monotone
  bound A := ((g.lip A).comp (f.lip A)).bound
  cut_push _ _ := by rw [f.cut_push, g.cut_push]
  cut_st _ := by rw [f.cut_st, g.cut_st]
  cut_box h _ _ := by rw [f.cut_box h, g.cut_box h]
  cut_hull h _ _ := by rw [f.cut_hull h, g.cut_hull h]

@[simp] theorem cut_comp (g : Beam Y Z) (f : Beam X Y) (x : X.Cut A) :
    (g.comp f).cut x = g.cut (f.cut x) := rfl

end Beam

end OAI.NumberTheory.Langlands.GaloisReciprocity
