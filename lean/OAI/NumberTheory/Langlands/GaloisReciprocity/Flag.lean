module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam
public import OAI.NumberTheory.Langlands.RankLipScore

/-!
# Flags on screens

We work throughout with finite-second-moment scores. Basic operations:
`R.run f` for a port, `X.play` for a static flag, `b.flag` for
transmission along a beam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {A B C : Alphabet}

namespace Rack

variable (R : Rack)

abbrev Flag (A : Alphabet) := Score2 (R.Cut A)

/-- Cylindrical extension and/or relabelling. -/
def run (f : Port A B) : R.Flag A → R.Flag B :=
  (R.pushHom f).toRankLip.mapScore2

@[simp] theorem ge_run (f : Port A B) (F : R.Flag A) (t : ℝ) :
    (R.run f F).ge t = R.push f (F.ge t) := rfl

@[simp] theorem run_refl (F : R.Flag A) : R.run (.refl A) F = F :=
  Score2.ext (funext fun _ => R.push_refl _)

theorem run_trans (f : Port A B) (g : Port B C) (F : R.Flag A) :
    R.run (f.trans g) F = R.run g (R.run f F) :=
  Score2.ext (funext fun _ => R.push_trans f g _)

@[simp] theorem run_port_symm (g : A.Gate B) (F : R.Flag A) :
    R.run g.symm.port (R.run g.port F) = F := by
  rw [← run_trans, Port.port_trans_symm, run_refl]

@[simp] theorem run_symm_port (g : A.Gate B) (F : R.Flag B) :
    R.run g.port (R.run g.symm.port F) = F :=
  R.run_port_symm g.symm F

end Rack

variable {S : Static}

namespace Screen

variable (X : Screen S)

/-- Display a static flag in this screen. -/
def play : S.Flag A → X.Flag A :=
  (X.stHom A).toRankLip.mapScore2

@[simp] theorem ge_play (D : S.Flag A) (t : ℝ) :
    (X.play D).ge t = X.st (D.ge t) := rfl

theorem play_run (f : Port A B) (D : S.Flag A) :
    X.play (S.run f D) = X.run f (X.play D) :=
  Score2.ext (funext fun _ => X.st_push f _)

end Screen

namespace Beam

variable {X Y Z : Screen S} (b : Beam X Y)

/-- Transmission of a flag. -/
def flag : X.Flag A → Y.Flag A :=
  (b.lip A).mapScore2

@[simp] theorem ge_flag (F : X.Flag A) (t : ℝ) :
    (b.flag F).ge t = b.cut (F.ge t) := rfl

@[simp] theorem flag_run (f : Port A B) (F : X.Flag A) :
    b.flag (X.run f F) = Y.run f (b.flag F) :=
  Score2.ext (funext fun _ => b.cut_push f _)

@[simp] theorem flag_play (D : S.Flag A) :
    b.flag (X.play D) = Y.play D :=
  Score2.ext (funext fun _ => b.cut_st _)

@[simp] theorem flag_id (F : X.Flag A) : (id X).flag F = F := rfl

@[simp] theorem flag_comp (c : Beam Y Z) (F : X.Flag A) :
    (c.comp b).flag F = c.flag (b.flag F) := rfl

end Beam

end OAI.NumberTheory.Langlands.GaloisReciprocity
