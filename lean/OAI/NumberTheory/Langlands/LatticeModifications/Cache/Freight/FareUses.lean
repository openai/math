module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Uncuff
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-! Freight edge support -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable {U : UFrame I} {R : Region M} {v w : Grain M.N}

theorem shoot_uses (g : Shoot M v w) :
    g.tape.Uses U R ↔ ∀ᶠ i in U.f, (M.bench i).s.Supports (R i) (g.val i).arr :=
  ⟨fun h => Eventually.mono h fun _ k => k () (), fun h => h.mono fun _ k _ _ => k⟩

theorem wire_uses {f : ∀ i, (M.bench i).Arr (v.aux i) (w.aux i)}
    (e : v.w = w.w) (h : ∀ᶠ i in U.f, (M.bench i).s.Supports (R i) (f i)) :
    (Shoot.fromWire M v w e f).tape.Uses U R :=
  (shoot_uses _).mpr (h.mono fun i k =>
    Guard.Safe.ofEq (x := v.atom i) (y := w.atom i) (Guard.ofRegion_safe R k)
      (congrArg deg (congrFun e i)))

theorem toll_uses {p q} {f : Tape M p q} (h : f.Uses U R) (v) :
    (toll f v).tape.Uses U R :=
  wire_uses _ (h.fire.mono fun _ k => k.wl _)

theorem haul_uses {g : Shoot M v w} (h : g.tape.Uses U R) (p) :
    (haul p g).tape.Uses U R := by
  have j := (((uncuff v (M.value p)).clear_band U R).seq (h.wr _)).seq
    ((uncuff w (M.value p)).clear_rewind U R)
  rw [uncuff_whisk, Tape.assoc, Rib.band_rewind, Tape.seq_id] at j
  exact j

