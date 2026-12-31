module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.AFExact

/-! # Passive edges -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}



namespace Lens
open _root_.CategoryTheory
variable {g : Focus O} (r : Lens g) {a : O.Scope}
variable (i j : a.Eye)

abbrev ray (d : i.p ⟶ j.p) : Mor (f.see U (r.wire i)) (f.see U (r.wire j)) :=
  (r.read i).hom ≫ₐ (g.gauge.beam d).app O.seed ≫ₐ (r.read j).inv

lemma support_ray (R : f.Roll U) (h : g.Films) {d}
    (go : O.edict.program.Go false i.p.val j.p.val d)
    {t} (hu : MX.Uses U t d) :
    R.stock.stored.Supports (U.cls t) (X := r.wire i) (Y := r.wire j)
      (r.ray i j (O.edict.program.arrow _ _ d)) := by
  let a := r.ray i j (O.edict.program.arrow _ _ d)
  have eq : a ≫ₐ R.stock.F.map (r.ι j) =
      R.stock.F.map (r.ι i) ≫ₐ g.l.read i.live j.live (d.wl _) := by
    unfold a ray
    erw [← Lens.via, Mor.seq_assoc, Mor.seq_assoc,
      ← Mor.seq_assoc (r.read j).inv, IsoA.inv_hom,Mor.aid_seq,
      h O.root go, ← Mor.seq_assoc,Lens.via]
    rfl
  have sup := (R.stock.stored.supports_passive _ (r.ι i)).seq
    (g.shade R i.live j.live (hu.wl _))
  erw [← eq] at sup
  intro m n s
  have e := sup s
  simp only [Stored.move_seq, Stored.move_passive] at e
  exact (R.scales.exact.map_monic (r.cell j).mono).cancel.mp e


lemma passive [Stock.StepLaw] (h : g.Films) (w : f.W.Inert) {d}
    (go : O.edict.program.Go false i.p.val j.p.val d)
    (hu : MX.Uses U (fun _ => ⊥) d) :
    (r.read i).hom ≫ₐ (g.gauge.beam (O.edict.program.arrow _ _ d)).app O.seed =
      (f.see U).map (Beamlet.lay r i j (O.edict.program.arrow _ _ d)) ≫ₐ (r.read j).hom := by
  refine Classical.epsilon_spec (p := fun u =>
      (r.read i).hom ≫ₐ (g.gauge.beam (O.edict.program.arrow _ _ d)).app O.seed =
      (f.see U).map u ≫ₐ (r.read j).hom) ?_
  let R : f.Roll U := Stock.step ..
  obtain ⟨u,e⟩ := (R.inert fun _ => w).arrow (r.support_ray i j R h go hu)
  refine ⟨u,?_⟩
  erw [e]
  unfold ray
  erw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]

lemma prints [Stock.StepLaw] (h : g.Films) (w : f.W.Inert)
    {d pad} {p : Plate d pad} (t : Beamlet O d) (v : t.SafeOn a p) :
    (t.band r v).Matches :=
  fun q k j i => passive r _ _ h w (t.calibr.go (p.cross q k j i)) (t.quiet _)


end Lens

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
