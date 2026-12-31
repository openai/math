module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.DockRights
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Uncorks

/-! # Projecting through freight cubes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable {U : UFrame I} {y : Finset ℕ} {p q s x : Batch M.N}

abbrev Ready (U : UFrame I) (y : Finset ℕ) (p : Batch M.N) :=
  (Tape.release M p).mx.Uncorks U y

variable (d : Bool)

theorem ship_uncorks {v} (h : Ready U y p) (j : Batch.Stays U v y) :
    (ship d p v).mx.Uncorks U y :=
  (h.wl j).seq (Rib.uncorks_hom _)

theorem banner_uncorks {v} (h : Ready U y p) (i : s.Stays U y)
    (j : Batch.Stays U v y) (k : x.Stays U y) :
    (banner d p s v x).mx.Uncorks U y :=
  (((ship_uncorks d h j).wl i).wr k).seq (Rib.uncorks_hom _)

variable {v w : Grain M.N}

theorem dock_uncorks (h : Ready U y p) (j : v.box.Stays U y) :
    (dock d p v).mx.Uncorks U y :=
  (Rib.uncorks_hom _).seq (ship_uncorks d h j)

theorem cube_uncorks (h : Ready U y p) (i : s.Stays U y)
    (j : v.box.Stays U y) (k : x.Stays U y) :
    (cube d p s v x).mx.Uncorks U y :=
  (((dock_uncorks d h j).wl i).wr k).seq (Rib.uncorks_hom _)

theorem exists_pilots (mask : ∀ i, M.Mask i) (h : Ready U y p) (k : Ready U y q)
    (j : v.box.Stays U y) (l : w.box.Stays U y)
    (f : Tape M (joint d p v.box) (joint d q w.box)) :
    ∃ g, Pilots d U f g ∧ ∀ a, f.Uses U a → g.tape.Uses U a := by
  obtain ⟨g,hg,ig⟩ := (dock_uncorks d h j).project (dock_uncorks d k l)
    (show Batch.Stays U (load p v).box y from j) f.mx
  exact ⟨(g.tape mask).shoot, Tape.same_cut hg.symm mask,
    fun a h => Tape.uses_cut (ig a h.mx) mask⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
