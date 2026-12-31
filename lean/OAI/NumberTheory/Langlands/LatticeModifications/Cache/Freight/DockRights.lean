module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads

/-! # Lifting through a dock -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable {p q : Batch M.N} {U : UFrame I} {v w : Grain M.N}
variable (d : Bool)

/-- Horizontal shuffle. -/
def jointUp (f : Tape M (joint d p v.box) (joint d q w.box)) (s x) :
    Tape M (joint d p (stack s v.box x)) (joint d q (stack s w.box x)) :=
  (shuffle d p s _ x).rewind.seq (((f.wl s).wr x).seq (shuffle d q s _ x).band)

def Pilots (U : UFrame I) (f : Tape M (joint d p v.box) (joint d q w.box))
    (g : Shoot M (load p v) (load q w)) : Prop :=
  ((dock d p v).seq f).Same U (g.tape.seq (dock d q w))

variable {d}

theorem Pilots.cube_up {f : Tape M (joint d p v.box) (joint d q w.box)} {g}
    (h : Pilots d U f g) (s x) :
    ((cube d p s v x).seq (jointUp d f s x)).Same U
      (((g.tape.wl s).wr x).seq (cube d q s w x)) := by
  unfold Pilots at h
  rw [cube, cube, jointUp, Tape.assoc, Rib.band_rewind_seq, ← Tape.assoc, ← Tape.assoc,
    ← Tape.wr_seq, ← Tape.wl_seq, ← Tape.wr_seq, ← Tape.wl_seq]
  exact ((h.wl s).wr x).seq (.refl _)

variable {H : Hedge M}

theorem legal_toll (ho : H.Open) {f : Tape M p q}
    (h : f.Uses H.st.U H.region) (v) :
    H.Legal (toll f v) :=
  ho.fromWire _ (h.fire.mono fun _ k => k.wl _)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
