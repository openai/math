module

public import OAI.NumberTheory.Langlands.LatticeModifications.WeaveBook

/-!
# Validity kit for column and section books
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


class ColKit : Prop where
  col_valid {T : Tray} {N : Ac.{0}} [Tensor N] {b : Book N Badge} {r : Book N Badges} :
    T.Names → b.Valid T.badges → r.Valid T.badges.powerset →
      (T.colBook b r).Valid T.kit.tokens

theorem ColKit.valid [ColKit] {T : Tray} {N : Ac.{0}} [Tensor N] {w : Dust.Weave N Badge}
    (n : T.Names) (v : w.Valid T.badges) :
    (T.weaveBook w).Valid T.kit.tokens :=
  Tray.weaveBook_valid_of_col n v (ColKit.col_valid n v.book v.rotor.strong.toValid)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
