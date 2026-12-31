module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Price
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Splice
public import OAI.NumberTheory.Langlands.TensionAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Law

/-!
# Inputs for the engine
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}
variable {I : Type} {Q : Palette S K.G I}

/-- Activated stage. -/
structure Launch (P : k.Peeler) (D : LowDeck k b F) (Q : Palette S K.G I) where
  stage : Stage P D
  core : Twist b Q.core
  full : Twist b Q.full
  double : Twist b (Q.core.prod Q.core)
  coreOK : Ready core
  fullOK : Ready full
  doubleOK : Ready double
  couple : Couple core (plain b Q.Fresh) full
  repeatKey : Couple core core double
  keep (s : ℝ) : core.bundle.Clear (b.trait (Q.k'.ge s))
  cold (s : ℝ) : core.bundle.Clear (b.trait (Q.cold.ge s))
  latch : double.bundle.Fits double.bundle (b.r.iso Q.latch).bdlGen
  dry (d : S.Cut Q.dry) : full.bundle.Clear (b.trait (S.push Q.dryPort d))
  tension : D.TensionLaw full P

namespace Launch

variable (z : Launch P D Q)

open Classical in
def engine : Engine F Q where
  degree X :=
    if h : ∃ e : Degree ((F.slot X).Cut Q.full), ∀ x, -e x = price D z.full x
    then h.choose else (F.fee X).degree _
  react x := answer D z.core x
  pot x := k.potential z.core.bundle (D.read x)

variable [Compatible R]

theorem fee (hx : X.Regular) (x : (F.slot X).Cut Q.full) :
    z.engine.fee x = price D z.full x := by
  have h := z.stage.price_degree z.fullOK.neutral hx
  dsimp only [Engine.fee, engine]
  rw [dite_eq_left h]
  exact h.choose_spec x

theorem xi (hx : X.Regular) (x : (F.slot X).Cut Q.full) :
    z.engine.xi x = k.xi z.full.bundle X.thick (D.read x) := by
  rw [Engine.xi, z.fee hx]
  exact z.stage.intercept_eq z.full x

theorem feeLaw : z.engine.FeeLaw where
  nonneg reg _ W := by rw [z.fee reg]; exact z.stage.price_nonneg z.fullOK.neutral reg _
  total reg _ := by rw [z.fee reg]; exact z.stage.price_top z.fullOK.neutral reg
  dry reg _ d W h := by
    rw [z.fee reg, z.fee reg]
    have e := z.stage.price_inf_st z.fullOK.neutral reg _ (z.dry d) W
    rwa [inf_eq_right.mpr h] at e
  clear reg _ t := by
    rw [z.fee reg, ← z.stage.price_top z.fullOK.neutral reg]
    have c := z.couple.clear_left z.stage.mount (b.r.neutral Q.Fresh) (z.keep t)
    rw [Palette.expand, ← Screen.st_push]
    simpa only [top_inf_eq] using! z.stage.price_inf_st z.fullOK.neutral reg _ c ⊤
  xi_into p hy hx _ W := by
    rw [z.xi hx, z.xi hy]
    exact z.stage.xi_into z.fullOK.neutral p hy W
  charges reg _ d Y h U W := by
    simp only [z.fee reg]
    exact z.tension.charges reg d Y h U W

end Launch
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
