module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Catalyst
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.PageProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StitchLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Offset
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss

/-!
# Amplifying a tape and its readings

No annual hypotheses for tape amplification; price statements
assume lamp hypotheses as specified. Uses posture extension
as for sewing auxiliary factors through.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {a b : Batch M.N} (E : Battery M) (i : I)

theorem incl (j : (a i).idx) :
    (M.into i (a i) j ▷ₐ E i) ≫ₐ (wireAmp E a i).hom =
      (adapter E a i j).hom ≫ₐ M.into i (amp E a i) j :=
  (ampSource E a i).incl_compare (ampDest E a i) j

theorem proj (k : (a i).idx) :
    (wireAmp E a i).hom ≫ₐ M.off i (amp E a i) k =
      (M.off i (a i) k ▷ₐ E i) ≫ₐ (adapter E a i k).hom := by
  have t : (wireAmp E a i).hom ≫ₐ M.off i (amp E a i) k ≫ₐ (adapter E a i k).inv =
      M.off i (a i) k ▷ₐ E i :=
    (ampSource E a i).compare_proj (ampDest E a i) k
  rw [← t, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

variable (f : Tape M a b)

private theorem entry (j : (a i).idx) (k : (b i).idx) :
    ∃ v : Ent (M.R i) (M.bench i).A ((amp E a i).term j) ((amp E b i).term k),
      (M.bench i).A.wr ((f.val i).at j k).eval (E i) ≫ₐ
        (M.bench i).F.map (adapter E b i k).hom =
      (M.bench i).F.map (adapter E a i j).hom ≫ₐ v.eval := by
  obtain ⟨_, u⟩ := Posture.writes_some ((f.val i).at j k)
  exact ⟨_, u.extend ⟨u.gain, rfl⟩⟩

private theorem raw :
    ∃ g : Tape M (amp E a) (amp E b), ∀ i,
      (M.bench i).A.wr (M.fire i (f.val i)) (E i) ≫ₐ
        (M.bench i).F.map (wireAmp E b i).hom =
      (M.bench i).F.map (wireAmp E a i).hom ≫ₐ M.fire i (g.val i) := by
  let g : Tape M (amp E a) (amp E b) := fun i j k => (entry E i f j k).choose
  refine ⟨g, fun i => ?_⟩
  let F := (M.bench i).F
  refine ((ampSource E a i).map F).ext_out fun j =>
    ((M.loomCable i (amp E b i)).map F).ext_in fun k => ?_
  change (F.map (M.into i (a i) j ▷ₐ E i) ≫ₐ _) ≫ₐ F.map (M.off i (amp E b i) k) =
    (F.map (M.into i (a i) j ▷ₐ E i) ≫ₐ _) ≫ₐ F.map (M.off i (amp E b i) k)
  simp only [Mor.seq_assoc]
  conv =>
    lhs
    rw [← AF.map_seq, proj, AF.map_seq,
      ← (M.bench i).A.wr_passive, ← (M.bench i).A.wr_passive,
      ← Mor.seq_assoc ((M.bench i).A.wr (M.fire ..) _), ← Mor.seq_assoc,
      ← Active.wr_seq, ← Active.wr_seq, Machine.fire_cell]
  conv =>
    rhs
    rw [← Mor.seq_assoc, ← AF.map_seq, incl, AF.map_seq, Mor.seq_assoc, Machine.fire_cell]
  exact (entry E i f j k).choose_spec

variable {i f}

/-- Amplified tape relation, year by year. -/
def Boost (p : Lamps M) (f : Tape M a b) (g : Tape M (amp E a) (amp E b)) :=
  ∀ i, (p i).eye.active.wr (f.map p i) (E i) ≫ₐ (glowAmp E b i p).hom =
    (glowAmp E a i p).hom ≫ₐ g.map p i

theorem boosted (p : Lamps M) (f : Tape M a b) :
    ∃ g, Boost E p f g := by
  obtain ⟨g, h⟩ := raw E f
  refine ⟨g, fun i => ?_⟩
  have k := congrArg (p i).eye.map (h i)
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, Bench.Eye.map_wr] at k
  exact k

def turn (L : Sb (glow p a i)) : Sb (glow p (amp E a) i) :=
  (glowAmp E a i p).hom.push ((p i).wr L (E i))

abbrev current (r : Receipts M a) : Receipts M (amp E a) := r
abbrev levelOf (E : Battery M) (i) := (M.bench i).rank (E i)

variable (hp : (p i).Full)
include hp

theorem turn_claim (P : Plate p) (r : Receipts M a) :
    turn E (P.claim r i) = P.claim (current E r) i := by
  apply eq_of_forall_ge_iff
  intro D
  change (((p i).eval.map (wireAmp E a i).hom).push _ ≤ D) ↔ _
  simp only [Plate.claim, Plate.packet, hp.bright.wr_finset, Mor.push_le_iff,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  refine forall_congr' fun j => ?_
  rw [← Mor.push_le_iff, hp.bright.wr_push, Active.wr_passive,
    ← Mor.seq_push, ← AF.map_seq, incl, AF.map_seq, Mor.seq_push, Mor.push_le_iff]
  erw [adapter, P.atom_extend hp.bright]

theorem defect_turn (L H : Sb (glow p a i)) :
    (p i).ν ((turn E L).defect (turn E H)) =
      (p i).ν (L.defect H) * levelOf E i :=
  ((p i).gap_push_monic (IsoA.hom_monic _) _ _).trans (hp.ν_defect_wr ..)

variable {E} {g : Tape M (amp E a) (amp E b)}

theorem turn_push (h : Boost E p f g) (L : Sb (glow p a i)) :
    turn E ((f.map p i).push L) = (g.map p i).push (turn E L) := by
  rw [turn, hp.bright.wr_push, ← Mor.seq_push, h, Mor.seq_push]
  rfl

theorem boost_ker (h : Boost E p f g) :
    (p i).ν (g.map p i).ker.obj =
      (p i).ν (f.map p i).ker.obj * levelOf E i := by
  rw [← ker_left _ (glowAmp E a i p).hom_isIso, ← h, (IsoA.hom_monic _).ker_seq,
    Tape.map, ← Bench.Eye.map_wr]
  exact hp.ν_ker_wr ..

theorem boost_range (h : Boost E p f g) :
    (p i).ν (g.map p i).range.quot =
      (p i).ν (f.map p i).range.quot * levelOf E i := by
  rw [← (glowAmp E a i p).hom_epic.range_seq, ← h, coker_right _ _ (IsoA.hom_isIso _),
    Tape.map, ← Bench.Eye.map_wr]
  exact hp.ν_coker_wr ..

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
