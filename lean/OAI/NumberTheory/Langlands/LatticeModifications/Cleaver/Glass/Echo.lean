module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Look

/-! # Lamp echo for a static deck -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Peak PIT Supply Lab Wall Rees
variable {r : Roster} {S : Shape r}
  {I : Type} {M : Machine I} {x : Pod S M}
open DG _root_.CategoryTheory

section
variable {V : Studio x.F}

structure Glass (x : Pod S M) (V : Studio x.F) (d : x.F → ℕ) where
  sb : Stencil x.F x.F
  sp : Stencil x.F x.P.ι
  bare : V.test.Pencil d sb
  paid : x.test.Pencil d sp

namespace Glass

variable {d : x.F → ℕ}
variable (p : Glass x V d)

abbrev deck : Deck x := ⟨_, d, p.paid.f⟩

structure Good : Prop where
  sb : ∀ z, p.sb.route z = z
  deck : p.deck.Good
  width (a : p.deck.Line) : (p.paid.f.obj a).val.tag.width = x.F.extend a.level

variable [RoofLaw]

/-- Echo criterion using a third common light whose two restrictions
are a coefficient postcomposition of the standard line lookup. -/
def Echo (q : x.Branch) (N : Metal) (f : x.test.Feasible N.C) (m : Seal.Mode)
    (θ : ((V.stage (orthant _)).sec m).C ⟶ (q.face N f).C)
    (R : Metal) (F : N.C ⟶ R.C) :=
  ∃ (l : AF V.heart.C N.heart) (J : Light (q.face N f).C R d),
    (Mint.mk N l).Good 1 ∧ R.Good ∧ F.Shows N.price R.price 1 ∧
    Light.Shines J (orthant _) p.sb (q.face N f).P.price 1 ∧
    q.showRep N f ≫ J = Light.post (N := R) (p.paid.light N) F ∧
    θ ≫ J = Light.post (N := R) (V.lamp (orthant _) m (Mint.mk N l) p.bare) F

end Glass
end
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

