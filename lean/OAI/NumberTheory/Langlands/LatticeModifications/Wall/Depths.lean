module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Box

/-!
# Boxes for classical scenes

Depths always in **natural logarithm** units.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster}

namespace Shape

abbrev Depths (S : Shape R) := (i : R.I) → (S.profile i).BoxIdx → ℝ

namespace Depths

variable {S : Shape R}

def const (s : ℝ) : S.Depths := fun _ _ => s

@[simp] lemma const_apply (s : ℝ) (i : R.I) (j) : (const s : S.Depths) i j = s := rfl

lemma const_mono : Monotone (const : ℝ → S.Depths) :=
  fun _ _ h _ _ => h

def Native (d : S.Depths) : Prop :=
  ∀ i, Profile.Native R.p (d i)

lemma Native.const {s : ℝ} (hs : 0 < s) :
    Native (Depths.const s : S.Depths) :=
  fun _ => .const (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le) hs

end Depths
end Shape

noncomputable section

variable {G : Ground}

abbrev FieldOver.depth (F : FieldOver G) := Tags.depth G.p F.K

lemma FieldOver.depth_anti (F : FieldOver G) : Antitone F.depth :=
  fun _ _ h => Witt.Frame.ideal_anti
    (div_le_div_of_nonneg_right h
      (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le)))

namespace Scene

variable {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

/-- Agreement as strings (not as framed strings). -/
def Near (d : S.Depths) (x y : C.Strings) : Prop :=
  ∀ i, Tags.String.Box F.depth (d i) (x i) (y i)

def box (x : C.Strings) (d : S.Depths) : Set C.Strings :=
  {y | C.Near d x y}

def ball (x : C.Strings) (s : ℝ) : Set C.Strings :=
  C.box x (.const s)

variable {C} {x y z : C.Strings} {d e : S.Depths}

@[refl, simp] lemma Near.refl (x : C.Strings) (d) : C.Near d x x := fun _ => .refl ..

@[symm] lemma Near.symm (h : C.Near d x y) : C.Near d y x := fun i => (h i).symm

@[trans] lemma Near.trans (h : C.Near d x y) (k : C.Near d y z) : C.Near d x z :=
  fun i => (h i).trans (k i)

lemma Near.mono (h : C.Near d x y) (le : e ≤ d) : C.Near e x y :=
  fun i => (h i).mono F.depth_anti (le i)

lemma Near.box_eq (h : C.Near d x y) : C.box x d = C.box y d :=
  Set.ext fun _ => ⟨h.symm.trans, h.trans⟩

variable (C)

@[simp] lemma mem_box (x : C.Strings) (d) : x ∈ C.box x d := Near.refl x _

@[simp] lemma mem_ball (x : C.Strings) (s) : x ∈ C.ball x s := Near.refl x _

lemma antitone_box (x : C.Strings) : Antitone (C.box x) :=
  fun _ _ h _ k => Near.mono k h

lemma antitone_ball (x : C.Strings) : Antitone (C.ball x) :=
  fun _ _ h => antitone_box C x (Shape.Depths.const_mono h)

end Scene

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
