module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Release
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-! # Evaluation adjunction -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Machine

variable (M) (i : I) {p q : Pkt (M.N i) Grade} {a b : M.N i}

local notation "MAT" => Mat (M.R i) (Bench.A (M.bench i))

theorem cap_isIso (a) : (M.cap i a).IsIso := by
  unfold cap
  have : Subsingleton (Pkt.atom (G := Grade) 0 a).idx := inferInstanceAs (Subsingleton Unit)
  let e := bipro.singleton (fun j => M.base i ((Pkt.atom (G := Grade) 0 a).term j)) ()
  exact (((M.R i).eta a).trans e.symm).hom_isIso

theorem cap_fire_off (f : MAT (.atom 0 a) p) (j) :
    (M.bench i).F.map (M.cap i a) ≫ₐ M.fire i f ≫ₐ (M.bench i).F.map (M.off i p j) =
      ((f.at () j).regrade (sub_zero _)).arr := by
  rw [cap, AF.map_seq, Mor.seq_assoc, fire_cell, ← Car.eta_act, Car.act_regrade]
  rfl

/-- Recognize a packet map from a grade-zero auxiliary by output value. -/
theorem cap_ext {f g : MAT (.atom 0 a) p}
    (e : (M.bench i).F.map (M.cap i a) ≫ₐ M.fire i f =
      (M.bench i).F.map (M.cap i a) ≫ₐ M.fire i g) :
    f = g := by
  apply Mat.ext
  rintro ⟨⟩ j
  have h : (f.at () j).regrade (sub_zero _) = (g.at () j).regrade (sub_zero _) := by
    apply Car.ext
    rw [← M.cap_fire_off, ← M.cap_fire_off, ← Mor.seq_assoc, e, Mor.seq_assoc]
  simpa using congrArg (fun t => t.regrade (sub_zero _).symm) h

theorem cap_release (p) :
    (M.bench i).F.map (M.cap i (M.wire i p)) ≫ₐ M.fire i (M.release i p) = aid _ := by
  apply ((M.bench i).F.mapBipro (M.wireBipro i p)).ext_in
  intro j
  change _ ≫ₐ (M.bench i).F.map (M.off i p j) = _ ≫ₐ (M.bench i).F.map (M.off i p j)
  rw [Mor.aid_seq, Mor.seq_assoc, cap_fire_off]
  simp [release, Mat.at]

theorem cap_liftCap (f : (M.bench i).Arr a b) :
    (M.bench i).F.map (M.cap i a) ≫ₐ M.fire i (M.liftCap i f) =
      f ≫ₐ (M.bench i).F.map (M.cap i b) := by
  apply ((M.bench i).F.mapBipro (M.wireBipro i (.atom 0 b))).ext_in
  rintro ⟨⟩
  change _ ≫ₐ (M.bench i).F.map (M.off i (.atom 0 b) ()) =
    _ ≫ₐ (M.bench i).F.map (M.off i (.atom 0 b) ())
  rw [Mor.seq_assoc, cap_fire_off, Mor.seq_assoc, ← AF.map_seq, cap, Mor.seq_assoc, into_off]
  erw [Mor.seq_aid]
  simp [liftCap, Mat.at, Ent.ofEq]
  rfl

/-- Strict release naturality even when slots overlap. -/
theorem release_nat (f : MAT p q) :
    (M.liftCap i (M.fire i f)).seq (M.release i q) = (M.release i p).seq f := by
  apply M.cap_ext
  rw [fire_seq, fire_seq, ← Mor.seq_assoc, cap_liftCap, Mor.seq_assoc, cap_release, Mor.seq_aid,
    ← Mor.seq_assoc, cap_release, Mor.aid_seq]

end Machine

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
