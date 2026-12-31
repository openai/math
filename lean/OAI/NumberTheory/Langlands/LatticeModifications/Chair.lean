module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeAPI
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Unit readings with a gauge

`Mint.first_eq` records exactly what happens to the map at the unit
spectator. It says this is just the gauged version of the original,
accounting also for change of scalar category. (What happens with
arbitrary spectator is more directly definitional.)

This is for seams e.g. when invoking the arithmetic meaning of a wire.

* `Atom.first`, `Station.first` (here) and `Stage.first` are literally
  the same for the corresponding structures: stage; atom of its hall;
  station of a booth.
* If the original stage is batched, `Atom.first_sum_proj` links the
  original unit reading with unbatched unit readings. This applies
  directly to `Stage.first` on a `Venue.batch`.
* For how to relate the original unit reading on an unbatched stage
  to the prescribed reading on an actual album seed, see
  `Album.SetUp.chair_eq`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

set_option autoImplicit false

namespace Pair

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

/-- The identification via the unit spectator. -/
def Atom.first {h : House S} (a : Atom h) :
    IsoA (h.real a.wire) (a.view (h.w (tUnit S))) :=
  (h.real.iso (tRUnit _)).symm.trans (a.run _)

def Station.first {b : Base S} {s : Format} (x : Station b s) (i : s.Label) :
    IsoA (x.real (x.wire i)) ((x.screen.view i) (b.w (tUnit S))) :=
  (x.real.iso (tRUnit _)).symm.trans ((x.compare i).app _)

namespace Atom

theorem first_sum_proj {h : House S} {I : Type} [Finite I] (f : I → Atom h) (i : I) :
    ((sum f).first).hom ≫ₐ bipro.proj _ i =
    h.real.map (bipro.proj _ i) ≫ₐ ((f i).first).hom := by
  change (h.real.map (tRUnit _).inv ≫ₐ (weigh _ _).hom) ≫ₐ _ = _
  rw [Mor.seq_assoc, weigh_proj, ← Mor.seq_assoc, ← AF.map_seq, ← tRUnit_inv_nat, AF.map_seq,
    Mor.seq_assoc]
  rfl

end Atom

end Pair

namespace Currency

open Pair

variable {R S E : Ac.{0}}
  [Tensor S] [Abel S] [Measured S]
  [Tensor R] [Abel R] [Measured R]
  [Abel E] [Measured E]

private lemma Tax.slip (t : Tax R S) (x : R) :
    t.map (tRUnit x).inv ≫ₐ (t.mul _ _).inv =
      (tRUnit _).inv ≫ₐ t x ◁ₐ t.unit.hom := by
  have h := IsoA.inv_natural (e := tRUnit (t x)) (e' := (t.mul x _).trans (t.iso (tRUnit x)))
    (f := t x ◁ₐ t.unit.hom) (g := aid _) (by rw [Mor.seq_aid]; exact t.runit _)
  rwa [Mor.aid_seq] at h

variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

omit [Abel E] [Measured E] in
/-- Unit spectator through a gauge change. -/
lemma Venue.first_change (v : Venue d r) (i : v.ix)
    (t : Tax R S) (x : R) (δ : IsoA (F (t x)) (F (v.stage.wire i))) :
    F.map (t.map (tRUnit x).inv) ≫ₐ F.map (t.mul _ _).inv ≫ₐ A.wr δ.hom _ ≫ₐ
      (v.stage.run i _).hom =
    δ.hom ≫ₐ (v.stage.first i).hom ≫ₐ (v.stage.view i).map (v.stage.w.map t.unit.hom) := by
  rw [← Mor.seq_assoc, ← AF.map_seq, Tax.slip, AF.map_seq, Mor.seq_assoc,
    ← Mor.seq_assoc (F.map (_ ◁ₐ _)), ← A.wr_natural, Mor.seq_assoc]
  -- naturality at the right unitor
  have h : δ.hom ≫ₐ F.map (tRUnit _).inv =
      F.map (tRUnit _).inv ≫ₐ A.wr δ.hom _ :=
    IsoA.inv_natural (e := F.iso (tRUnit _)) (e' := F.iso (tRUnit _)) (A.wr_unit _)
  have k : F.map (v.stage.wire i ◁ₐ t.unit.hom) ≫ₐ (v.stage.run i _).hom =
      (v.stage.run i _).hom ≫ₐ (v.stage.view i).map (v.stage.w.map t.unit.hom) :=
    (v.stage.bus i).natural _
  rw [k, ← Mor.seq_assoc, ← h, Mor.seq_assoc, ← Mor.seq_assoc (F.map _)]
  rfl

lemma Mint.first_eq {v : Venue d r} {t : Tax R S} (x : Mint t v) (i : x.ix) :
    ((x.lodge.down.atom i).first).hom =
    (x.twist i).hom ≫ₐ (v.stage.first (x.idx i)).hom ≫ₐ
      (v.stage.view (x.idx i)).map (v.stage.w.map t.unit.hom) :=
  v.first_change _ t _ _

end Currency
end OAI.NumberTheory.Langlands.LatticeModifications
