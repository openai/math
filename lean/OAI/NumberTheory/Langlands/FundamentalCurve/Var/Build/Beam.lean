module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Carry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Rig


/-!
# Spectator on screen
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

lemma liftSail_cyl {z : Ctx R.Bundle} (y : Ctx R.Bundle) (X : (x.pair z).space.Cut) :
    liftSail X y.space.gen = cyl[(inl x y).pair (.refl z)] X := by
  have e : (inl x y).pair (.refl z) =
      (inl (x.pair z) y).trans
        ((Iso.assoc ..).trans <|
          ((Iso.refl x).pair (Iso.braid ..)).trans (Iso.assoc ..).symm).emb :=
    Emb.ext (by rintro (_ | _) <;> rfl)
  rw [e,insertA_trans,insertA_inl,insertA_iso,
    Iso.cohGen_trans,Iso.cohGen_assoc,Iso.cohGen_trans,Iso.cohGen_pair,
    Iso.cohGen_refl,Iso.cohGen_braid,Iso.cohGen_symm,Iso.cohGen_assoc,
    liftSail,Sb.tensor_top]
  rfl

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}

lemma Deck.screen_sail (D : Deck t) (v : t.Valid) {w} (hw : 0 ≤ w)
    (hx : x.Neutral) (hy : y.Neutral)
    (X : x.space.Cut) (hX : t.s.Core x.space X) :
    liftSail (D.screen w x X) y.space.gen =
      D.screen w (.leaf (x.pair y).space) (X.tensor ⊤) := by
  rw [D.screen_pack, liftSail_cyl,D.insert_screen v hw _ (hx.pair hy) _ hX,
    insertA_inl,Sb.tensor_top]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
