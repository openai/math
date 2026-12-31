module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Rewind

/-! # Redeeming the joint claim via a unary tape that factors product -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter
open scoped Ac
variable {I : Type} {M : Machine I} {s : PIT.Station I} {w : Qty}
variable {p : Lamps M} {slots : Finset ℕ} {q a b : Batch M.N} {rev : Bool}

def Redeems (U : UFrame I) (f : Tape M q (mixed a b rev)) :=
  ∀ᶠ i in U.f, ∃ k, M.Rewinds i (a i) (q i) (M.value b i) k ∧
    (M.bench i).F.map k ≫ₐ f.fire i = (M.bench i).F.map (mix M a b rev i)

variable {f : Tape M q (mixed a b rev)}

namespace Redeems

private lemma cash {i} {k}
    (h : (M.bench i).F.map k ≫ₐ f.fire i = (M.bench i).F.map (mix M a b rev i)) :
    (p i).eval.map k ≫ₐ f.map p i = (p i).eval.map (mix M a b rev i) := by
  have := congrArg (p i).eye.map h
  rw [Bench.Eye.map_seq, Bench.Eye.map_passive, Bench.Eye.map_passive] at this
  exact this

theorem iso (h : Redeems s.U f)
    (g : Stock s p slots) (x : Crossing s w slots a b rev) :
    ∀ᶠ i in s.U.f, (f.map p i).IsIso := by
  filter_upwards [h, x.mix_iso g] with i hk iso
  obtain ⟨k,z,d⟩ := hk
  exact .of_seq_right (by rw [cash d]; exact AF.map_isIso _ iso)
    (AF.map_isIso _ z.isIso)

variable {P Q : Plate p}

/-- Variant of `Rewinds.packet` transporting arbitrary slips. -/
private lemma forward {i} {k} (z : M.Rewinds i (a i) (q i) (M.value b i) k)
    (d : (M.bench i).F.map k ≫ₐ f.fire i = (M.bench i).F.map (mix M a b rev i))
    (g : (p i).Bright)
    (Q : Plate p) (u : Receipts M q)
    (hu : ∀ j, (u i j).Valid (word ((q i).term j))) :
    ∃ r : (a i).idx → Slip M i, (∀ j, (r j).Valid (word ((a i).term j))) ∧
      vendor p a b rev i (Q.packet i (a i) r) = (f.map p i).push (Q.claim u i) := by
  obtain ⟨e,h⟩ := z
  refine ⟨fun j => u i (e j), ?_, ?_⟩
  · intro j
    obtain ⟨hj,_⟩ := h j
    have l : word ((a i).term j) = word ((q i).term (e j)) := congrArg undeg hj
    rw [l]
    exact hu _
  rw [vendor, ← cash d, Mor.seq_push]
  congr 1
  rw [Plate.claim, Plate.packet, Plate.packet, g.wr_finset]
  apply eq_of_forall_ge_iff
  intro T
  rw [Mor.push_le_iff]
  simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies]
  rw [← e.forall_congr_right]
  refine forall_congr' fun j => ?_
  obtain ⟨hj,hk,v⟩ := h j
  rw [← Mor.push_le_iff, g.wr_push, Active.wr_passive, ← Mor.seq_push,
    ← AF.map_seq, v, AF.map_seq, Mor.seq_push, Machine.atom_turn g]


theorem claims (h : Redeems s.U f)
    (g : Stock s p slots) (x : Crossing s w slots a b rev)
    (k : Mercy s w slots P Q) (u v)
    (hu : Receipts.Valid s.U u) (hv : Receipts.Valid s.U v) :
    Matches s p (P.claim v) (fun i => (f.map p i).push (Q.claim u i)) := by
  classical
  let r : Receipts M a := fun i => Classical.epsilon fun z =>
    (∀ j, (z j).Valid (word ((a i).term j))) ∧
    vendor p a b rev i (Q.packet i (a i) z) = (f.map p i).push (Q.claim u i)
  have D : ∀ᶠ i in s.U.f, (∀ j, (r i j).Valid (word ((a i).term j))) ∧
      vendor p a b rev i (Q.claim r i) = (f.map p i).push (Q.claim u i) := by
    filter_upwards [h,hu] with i hi hui
    obtain ⟨_,z,d⟩ := hi
    exact Classical.epsilon_spec (forward z d ⟨(g.aboard.furnished i).rich⟩ Q u hui)
  have B := k _ _ _ x v r hv (D.mono fun _ di => di.1)
  constructor
  · refine Tendsto.congr' ?_ B.1
    filter_upwards [D] with i di using by rw [di.2]
  · refine Tendsto.congr' ?_ B.2
    filter_upwards [D] with i di using by rw [di.2]

theorem pay (h : Redeems s.U f)
    (g : Stock s p slots) (x : Crossing s w slots a b rev)
    (k : Mercy s w slots P Q) :
    f.Sends s Q P ∧ f.Fills s Q P :=
  ⟨fun _ _ i j => (h.claims g x k _ _ i j).2,
   fun _ _ i j => (h.claims g x k _ _ i j).1⟩

end Redeems
end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
