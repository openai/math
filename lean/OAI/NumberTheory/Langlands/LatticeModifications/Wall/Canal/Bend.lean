module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PorticoShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still

/-!
# Dropping a level of a portico
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Portico
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space}

variable {O'' : Layer S'} {L : Model O'' T'}

section
variable (P : Portico M N src) (f : N.Map L)
    (e : f.layer.e = 1) (eqv : N.act.Equivariant L.act f.map)

def bend : Portico M L src where
  tgt := P.tgt ≫ f.map
  base u := (shift_base f e _).trans (P.base u)
  map := P.map.trans eqv.map
  cover := P.cover

lemma bend_actor {A} (a : (M.gd.restrict src).arr A) :
    ((bend P f e eqv).map.arr.app a).actor =
      Actor.lower f.layer.le (P.map.arr.app a).actor := rfl

lemma bend_sp : (bend P f e eqv).sp = P.sp ≫ f.special.map := by
  ext A x
  apply L.inj_spIncl
  exact congrArg (fun m => m.app (P.sp.app x)) f.comm.symm

lemma bend_actor_sp {A} (a : (M.foyer src).arr A) :
    ((bend P f e eqv).spMap.arr.app a).actor =
      Actor.lower f.layer.le (P.spMap.arr.app a).actor := by
  rw [Portico.sp_actor, Portico.sp_actor, bend_actor]

lemma bend_top : (bend P f e eqv).top = P.top ≫ f.layer.sp := by
  unfold Portico.top
  rw [bend_sp, Category.assoc, f.special.over, Category.assoc]

end

variable (n : ℕ)

def lowerMap (N : Model O' T') (h : n ≤ O'.level) :
    N.Map (Stage.trivial ((Layer.plain S' n).reframe T')) :=
  Model.toPlain (O'.forgetPlain h) rfl

lemma lowerEqv (N : Model O' T') (h : n ≤ O'.level) :
    N.act.Equivariant ((Layer.plain S' n).reframe T') (lowerMap n N h).map :=
  N.equivariant.trans ((O'.forgetPlain h).equivariant_total rfl)

/-- Drop target to plain atlas at level n. -/
def ebb (P : Portico M N src) (h : n ≤ O'.level) :
    Arch M (.plain S' n) T' src :=
  bend P (lowerMap n N h) rfl (lowerEqv n N h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
