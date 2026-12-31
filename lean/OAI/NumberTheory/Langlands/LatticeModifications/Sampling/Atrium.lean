module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AccessCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tiler

/-! # Basic geometric hypotheses on selection and cut system -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}

structure Atrium (H : Hasse s d) : Prop extends Y.Firm d where
  atlas : Charted (S.atlas O.level)
  layer_sp : Charted O.sp
  high : S.Altitude O.level
  selected : PQPProper (s.inc ≫ Y.special.map)
  cuts : H.Proper (S.overhead O.level)
  pure_end : H.FinalPure
  access : H.Welcoming

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
