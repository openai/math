module

public import OAI.NumberTheory.Transcendence.Eff.Cx

/-! # Effective operations on fibers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.CxEff.Fiber

open Cx

local macro "TERM " X:ident ppSpace Y:ident ppSpace f:ident ppSpace i:ident ", " b:term : term =>
  `(ALL ($X:ident : Cx) ($Y:ident : Cx) ($f:ident : $X ⟶ₖ $Y) ($i:ident : ℤ)
      [ERep (Cx.E $X $i)] [ERep (Cx.E $Y ($i-1))], $b)

@[effect] lemma fst :
    Can (TERM X Y f i, getE (fiber.fst (f := f) (i := i))) := by
  eff_intro' X Y f i
  eff_change getE (AddMonoidHom.fst (X.E i) (Y.E (i-1)))
  eff

@[effect] lemma snd :
    Can (TERM X Y f i, getE (fiber.snd (f := f) (i := i))) := by
  eff_intro' X Y f i
  eff_change getE (AddMonoidHom.snd (X.E i) (Y.E (i-1)))
  eff

@[effect] lemma mk :
    Can (TERM X Y f i, getE (fiber.mk (f := f) (i := i))) := by
  eff_intro' X Y f i x y
  eff_change getE (x,y)
  eff

@[effect] lemma fiber_enumerate :
    Can (TERM X Y f i,
      enumerate (X.E i) ⟶ₑ enumerate (Y.E (i-1)) ⟶ₑ enumerate ((fiber f).E i)) := by
  eff_intro' X Y f i +_ +_
  eff_change enumerate (X.E i × Y.E (i-1))
  eff

@[effect] lemma fiber_semiEqE :
    Can (TERM X Y f i,
      semiEqE (X.E i) ⟶ₑ semiEqE (Y.E (i-1)) ⟶ₑ semiEqE ((fiber f).E i)) := by
  eff_intro' X Y f i +_ +_
  eff_change semiEqE (X.E i × Y.E (i-1))
  eff

@[effect] lemma fiber_decEqE :
    Can (TERM X Y f i,
      decEqE (X.E i) ⟶ₑ decEqE (Y.E (i-1)) ⟶ₑ decEqE ((fiber f).E i)) := by
  eff_intro' X Y f i +_ +_
  eff_change decEqE (X.E i × Y.E (i-1))
  eff

@[effect] lemma fiber_addGroupOps :
    Can (TERM X Y f i,
      addGroupOps (X.E i) ⟶ₑ addGroupOps (Y.E (i-1)) ⟶ₑ addGroupOps ((fiber f).E i)) := by
  eff_intro' X Y f i +_ +_
  eff_change addGroupOps (X.E i × Y.E (i-1))
  eff

@[effect] lemma smul :
    Can (TERM X Y f i,
      ALL (R : Type*) [Ring R] [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] [ERep R],
      smulOps R (X.E i) ⟶ₑ smulOps R (Y.E (i-1)) ⟶ₑ smulOps R ((fiber f).E i)) := by
  eff_intro' X Y f i R +_ +_
  eff_change smulOps R (X.E i × Y.E (i-1))
  eff

@[effect] lemma ops :
    Can (ECX X Y, INPUT f : X ⟶ₖ Y, cxOps (fiber f)) := by
  eff_intro' X Y f
  eff_split
  · eff
  · eff_intro i j h x
    rw [← fiber.mk_eta ((fiber f).d h x), fiber.fst_d, fiber.snd_d]
    eff

@[effect] lemma π :
    Can (RCX X Y, ALL f : X ⟶ₖ Y, getE (fiber.π f)) := by
  eff_intro' X Y f i
  rw [fiber.π_f]
  eff

@[effect] lemma ι :
    Can (RCX X Y, ALL f : X ⟶ₖ Y,
      (INPUT i, getE (0 : X.E i)) ⟶ₑ getE (fiber.ι f)) := by
  eff_intro' X Y f i x
  rw [fiber.ι_f_apply]
  eff

@[effect] lemma δ :
    Can (ECX X Y, ALL f : X ⟶ₖ Y, INPUT i j : ℤ, ALL h : i+1=j, getE (fiber.δ f h)) := by
  unfold fiber.δ
  eff

@[effect] lemma map :
    Can (RCX X Y X' Y', ALL (f : X ⟶ₖ Y) (g : X' ⟶ₖ Y'),
      INPUT (a : X ⟶ₖ X') (b : Y ⟶ₖ Y'), ALL w : g.comp a = b.comp f, getE (fiber.map a b w)) := by
  eff_intro' X Y X' Y' f g a b w i x
  rw [← fiber.mk_eta ((fiber.map a b w).f i x), fiber.fst_map, fiber.snd_map]
  eff

@[effect] lemma lift :
    Can (RCX Z X Y, ALL f : X ⟶ₖ Y,
      INPUT a : Z ⟶ₖ X, ALL H : Homotopy (f.comp a) 0, getE H.s ⟶ₑ getE (fiber.lift a H)) := by
  eff_intro' Z X Y f a H i z
  rw [← fiber.mk_eta ((fiber.lift a H).f i z), fiber.fst_lift, fiber.snd_lift]
  eff

end OAI.NumberTheory.Transcendence.Effective.CxEff.Fiber
