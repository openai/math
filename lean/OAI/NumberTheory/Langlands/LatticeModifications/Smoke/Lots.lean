module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Beacon

/-! Parking: see `Garage` for existence, `Beacon` for pins. Here are examples -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT DG
variable {I J : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable {e : Spool f U} {g : Focus O} (k : Camera e g)

lemma gets (d : Cell f U) :
    ∃ u : O.fol.room.Region → d.Annual,
      Fresh (sign e g) (d := d.val) (fun r => d.paid e (u r)) ∧
      Nonempty (Beacon k.cue (d := d.val) (fun r => d.paid e (u r))) := by
  obtain ⟨u,h⟩ := fresh e (x := tUnit _) (y := d.val)
    (fun i => (len_tUnit _).trans (d.one i).symm)
  have v : Fresh (sign e g) (d := d.val) (fun r => d.paid e (u r)) :=
    h.mono fun _ w => ⟨w.1,w.2.1⟩
  exact ⟨u,v,beacon k.jitter v⟩

variable {k} {b : J → f.A U} {p : Park b}
variable {u : O.fol.room.Region → p.d.Annual}
variable (B : Beacon k.cue (d := p.d.val) (fun r => p.d.paid e (u r)))

lemma shows (x) :
    ∀ᶠ r in O.fol.room.tails, ∀ j,
      k.cue.Sees x (e.toEcho.cue _ _ (p.shot (u r) j)) (B.pin r _ (p.rewire j)).hom :=
  (B.reflects k.plays x).mono fun _ h j => by rw [← p.pulse_eq]; exact h _

local notation "S" => k.showpiece.action

lemma pins {X Y} (a : Mor X Y) :
    ∀ᶠ r in O.fol.room.tails, ∀ ⦃i j⦄ (h : Mor (b i) (b j)) z, p.Matches h z →
      (S).map a h ≫ₐ (B.pin r Y (p.rewire j)).hom =
        (B.pin r X (p.rewire i)).hom ≫ₐ (S).map a ((f.via U).map z) :=
  (B.intertwines a).mono fun _ w _ _ _ _ h => w _ _ _ _ h

omit [Db.Law] in
lemma countableFilter [U.CI] : CountableInterFilter O.fol.room.tails := by
  have h (T : Store.{0}) [DirectedStore T] : CountableInterFilter T.tails := inferInstance
  exact h (U.store (fun _ => f.T))

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
