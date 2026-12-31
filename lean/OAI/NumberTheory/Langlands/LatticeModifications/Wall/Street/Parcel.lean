module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Door
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren
import OAI.NumberTheory.Langlands.LatticeModifications.Proximity
import OAI.NumberTheory.Langlands.LatticeModifications.StampKey
import OAI.NumberTheory.Langlands.LatticeModifications.AtStd

/-!
# Extract the residue gauge from an activated piece
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Langlands
open Langlands.AG Space
variable {R : Roster} {S : Shape R}

open uBranch latSpace
variable {q : Eon} (h : q.Valid S 0) (i : R.I) {A : R.Alg}

private abbrev keyhole :
    h.piece i ⟶ isoJet R.p R.k R.n R.E q.t :=
  pb.fst .. ≫ pb.fst .. ≫ key ..

private lemma key_ends (d : h.piece i A) :
    (isoJet.src ..).app ((keyhole h i).app d) = std _ _ _ _ ∧
    (isoJet.tgt ..).app ((keyhole h i).app d) = std _ _ _ _ := by
  let b := d.1.1.1.1
  refine ⟨key_src b, ?_⟩
  have ha : (atlas ..).app b = (h.path i).app d.1.2 := d.2
  have hb : (marked.piece _ _ _ _ 0).mem ((result ..).app b) := by
    rw [show (result ..).app b = d.1.1.1.2.1 from d.1.1.2]
    exact d.1.1.1.2.2
  have e : ((atlas ..).app b).base = std _ _ _ _ := by
    rw [ha]
    exact congrArg (fun f : S.atlas q.l ⟶ R.bases => (f.app d.1.2) i)
      (S.run_foot h.fits)
  exact (Within.zero.mp (key_bound b.1 b.2 hb)).symm.trans e

private lemma key_jet [PerfectRing A R.p]
    (pos : 0 < (q.t : ℕ∞)) (d : h.piece i A)
    (b : Badge S A) (hb : h.Named i b d) (g : Gauge R.n R.E (WittVector R.p A))
    (hg : Gauge.laurent g = b.g i) :
    (keyhole h i).app d =
      (jetPerf.arrow _ _ _ _ pos).app (jetPerf.trunc q.t g⁻¹) := by
  have e : shed q.t q.m (b.mark i).ticket = d.1.1.1.1 := hb.slot
  change (key ..).app d.1.1.1.1 = _
  rw [← e, shed_key, (b.mark i).marker_ticket, ← hg,
    ← map_inv, ← map_inv, jetPerf.arrow_trunc, ← Lats.pt_std]
  have : ghostGauge.rat (Gauge.laurent g⁻¹) =
      ghostGauge.pt (A := A) (Gauge.map (algebraMap _ _) g⁻¹) := by
    rw [IsScalarTower.algebraMap_eq _ (Witt.Laurent R.p A)]
    rfl
  rw [this,isoJet.ofGauge_pt]

private lemma key_lift (pos : 0 < (q.t : ℕ∞)) :
    ∃ f : h.piece i ⟶ jetPerf R.p R.k R.n R.E q.t,
      f ≫ jetPerf.arrow _ _ _ _ pos = keyhole h i := by
  have sq := jetPerf.arrow_square (k := R.k) (p := R.p) (n := R.n) (E := R.E) pos
  refine ⟨_, sq.lift_fst (keyhole h i) (toPt _) ?_⟩
  exact Space.hom_ext fun _ d ↦ Prod.ext (key_ends h i d).1 (key_ends h i d).2

lemma extract {k : ℕ∞} (le : k ≤ q.t) :
    ∃ f : h.piece i ⟶ Door R k,
      ∀ {A : R.Alg} [PerfectRing A R.p] (d : h.piece i A)
        (b : Badge S A), h.Named i b d →
        ∀ g : Gauge R.n R.E (WittVector R.p A), Gauge.laurent g = b.g i →
        Gauge.trunc k g = f.app d := by
  have pos : 0 < (q.t : ℕ∞) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q.t)
  obtain ⟨f,hf⟩ := key_lift h i pos
  let a : h.piece i ⟶ jetPerf R.p R.k R.n R.E q.t :=
    { app x := (f.app x)⁻¹
      naturality φ x := by rw [Gr.base_inv,f.naturality] }
  refine ⟨a ≫ perfection.proj .. ≫ jet.lower le, ?_⟩
  intro A _ d b hb g hg
  have ed : f.app d = jetPerf.trunc q.t g⁻¹ := by
    refine (jetPerf.arrow_square pos).app_ext ?_ rfl
    rw [← Space.comp_app, hf]; exact key_jet h i pos d b hb g hg
  rw [Space.comp_app,Space.comp_app,jet.lower_app,← jetPerf.raw_def]
  rw [show a.app d = (f.app d)⁻¹ from rfl, ed, map_inv (jetPerf.trunc _),
      inv_inv, jetPerf.raw_trunc,Gauge.lower_trunc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
