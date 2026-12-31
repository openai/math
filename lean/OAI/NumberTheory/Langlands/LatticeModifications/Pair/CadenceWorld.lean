module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.Counts.LengthExact
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Cadence programs in localization

Their length criterion (`Reads`) includes **all** positive quotients
in the outer-accuracy localization. In particular obtain the
exact-complex conclusion for all those quotients.

Work over an enhanced good station (`Player`); the enhancement is
available by the `Station.Good` assumption (`Screen.Projects`).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Oratorio
open scoped Ac
open _root_.CategoryTheory Filter Topology

namespace Gauge

public lemma tends (U : UFrame ℕ) (a : ℕ → ℝ) :
    (one U).bar a = 0 ↔ Tendsto a U.f (𝓝 0) := by
  simpa [one] using (one U).bar_eq_zero a

lemma Air.represent [BUP.Law] {I : Type} {g : Gauge I} {C : I → DG.DGCat.{0}}
    [∀ i, DG.Stable (C i)] {P : BUP.Prices C}
    (X : g.Air P) {Y : (g.world P).ac} (f : Mor X.obj Y) :
    ∃ (Z : g.Air P) (e : IsoA Y Z.obj)
      (t : ∀ i, Mor (X.component i) (Z.component i)),
      X.arrow Z t = f ≫ₐ e.hom := by
  let K := g.fog P
  have v := (g.clear P).valid
  obtain ⟨Y',⟨e⟩⟩ := v.exists_rep ((g.world P).unpack Y)
  obtain ⟨Z,s,t,h,eq⟩ := v.verdier.cospan (X := X) (Y := Y') (f.untri ≫ e.inv)
  let d := e.symm ≪≫ asIso (K.q.h.map s)

  have h : X.map Z (fun i => (K.eval i).h.map t) = K.q.h.map t :=
    congrArg K.q.h.map (K.pre_hom_ext fun i => K.eval_hom _ i)
  erw [Category.assoc] at eq
  exact ⟨Z,⟨(g.world P).packMor d.hom,(g.world P).packMor d.inv,
    d.hom_inv_id,d.inv_hom_id⟩,
    fun i => (C i).triCat.packMor ((K.eval i).h.map t), h.trans eq.symm⟩

end Gauge

namespace Cadence

variable [Serre.Available.{0}] [BUP.Law] [ScopeAPI]

@[expose] public def over (U : UFrame ℕ) {v : Venue} {s : Format} (x : Player v s) :
    Orchestra (Gauge.one U) (fun _ => v) s := .gather _ (fun _ => x)

variable {v : Venue} {s : Format} (U : UFrame ℕ) (x : Player v s) (Q : Batteries v.S)

public abbrev val (χ : x.base.cat → ℝ) (T : (over U x).C.ac) :=
  (Gauge.one U).value (over U x).P (fun _ => χ) ((over U x).C.unpack T)

public lemma good : (over U x).seed.Good (rhythm U Q) :=
  { (over U x).good with amplify := fun h => (over U x).good.amplify (fun _ => Q.one (h _)) }


variable {U x Q} {χ : x.base.cat → ℝ} {p : Program x.x.box} {P : Cert (rep x.x.box)}
  {a : seqs v.S}
open Gauge (tends)
local notation "o" => over U x

public lemma positive (k : Key (over U x) a) :
    Positive U x.x k.req ↔ (over U x).G.Epi k.arrow := by
  constructor
  · intro h
    exact ⟨(o).pos _, ((o).scope.pos_iff k.tgt).mpr
      (fun i j e => (tends ..).mpr (h.pos _ _ e)), fun i =>
      (k.epi i).mpr ((tends ..).mpr (h.epi i))⟩
  · intro h
    exact ⟨k.tgt.2, fun i j e =>
      (tends ..).mp ((((o).scope.pos_iff k.tgt).mp h.target) _ _ e), fun i =>
        (tends ..).mp ((k.epi i).mp (h.epic i))⟩

omit [BUP.Law] in
lemma kernel (k : Key o a) (V) :
    Kernel U x.x k.req V ↔
      ((o).seed.output k.arrow s.box).ker = (o).seed.real.sub V :=
  ((k.ker _ (coords_self V)).trans (tends ..)).symm

variable (U x) in
public abbrev Bounded (χ : x.base.cat → ℝ) :=
  Gauge.Bound (o).P (fun _ => χ) 4


/-- Equivalence of the program criterion with length accounting at
all positive quotients in localization. -/
public theorem reads_iff (b : Bounded U x χ) :
    Reads U x.x Q χ p P ↔
      (o).seed.Counts (rhythm U Q) (val U x χ) (batch fun _ => p) P := by
  constructor
  · intro r
    refine ⟨fun _ => r.battery, r.closed, ?_⟩
    intro a V T f hf ker test
    obtain ⟨Z,e,t,eq⟩ := ((o).root a).represent f
    let k : Key o a := ⟨Z,t⟩
    change k.arrow = _ at eq
    refine (((Gauge.one U).clear (o).P).reads b Z e.symm.untri).trans
      (r.length ((positive k).mpr ?_) ((kernel k _).mpr ?_) test)
    · rw [eq]
      refine ⟨hf.source, (o).grid_good.of_iso hf.target e, fun i => ?_⟩
      rw [AF.map_seq]
      exact (hf.epic i).seq (((o).G.eval i).iso e).hom_epic
    · rw [eq,Seed.output_seq]
      exact ((((o).G.eval s.box).iso e).hom_monic.ker_seq ..).trans ker
  · intro r
    refine ⟨r.battery 0, r.closed, ?_⟩
    intro a V q h ker test
    let k : Key o a :=
      ⟨⟨fun n => x.base.cat.unpack (q n).tgt, h.phases⟩, fun n => (q n).arrow⟩
    exact (k.tgt.value b).symm.trans
      (r.length ((positive k).mp h) ((kernel k _).mp ker) test)


public lemma additive (b : Bounded U x χ) {X Y Z : (o).C}
    (h : (o).C.ext X Y Z) :
    val U x χ ((o).C.pack Y) = val U x χ ((o).C.pack X) + val U x χ ((o).C.pack Z) :=
  ((Gauge.one U).clear (o).P).charge b h

public lemma valid (r : Reads U x.x Q χ p P) (b : Bounded U x χ) :
    (o).seed.Valid (rhythm U Q) (val U x χ) (batch fun _ => p) P :=
  ((reads_iff b).mp r).valid (good U x Q) (additive b)

end Cadence

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
