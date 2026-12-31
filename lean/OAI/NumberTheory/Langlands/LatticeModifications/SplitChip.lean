module

public import OAI.NumberTheory.Langlands.Lot

/-!
# Splitting the workers from the scanners

Both on a chip and through a weave.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab

namespace TrimBits

variable (b : TrimBits) (m : Micro)

def hands := (b.leaves m).erase none

def wages := m.leafTail 0 ^ (b.hands m).card

lemma wages_pos : 0 < b.wages m := by unfold wages; positivity

@[simp] lemma scanner_hands : none ∉ b.hands m := Finset.notMem_erase _ _

@[simp] lemma worker_hands (w : m.Worker) : some w ∈ b.hands m ↔ b.work w.1 = true := by simp [hands]

lemma split (h : b.scan) :
    CatWords (b.hands m) {none} (b.leaves m) := by
  constructor
  · simp
  · rw [Finset.union_comm, Finset.singleton_union, hands, Finset.insert_erase]
    simpa

lemma lot_split (h : b.scan) (a : ℝ) : b.lot m a = b.wages m * m.leafTail a := by
  rw [lot, ← (b.split m h).eq, Finset.prod_union (b.split m h).disj,
    Finset.prod_singleton, wages, ← Finset.prod_const]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  cases j
  · simp at hj
  · rfl

end TrimBits

variable {K : LabelKit}

section

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

namespace Chassis

variable (h : Chassis c) (R : RateAtlas K) (x : Chip) (m : Micro) (b : TrimBits)

abbrev handsLab := stack (h.leafLab R x m) (b.hands m)

def fasten (hb : b.scan) :
    Gate ((h.handsLab R x m b).prod (h.leafLab R x m none)) (h.keptLab R x m b) :=
  ((Gate.refl _).prod (stack.single _ none).symm).trans (stack.merge _ (b.split m hb))

end Chassis

namespace Vox

variable {h : Chassis c} {m : Micro} [GenericKit.{0}] {p : Nat.Primes} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  (D : Vox R p C) (x : Chip) (b : TrimBits) (s : ∀ j, h.Songs p m j)

def hands : D.cuts (h.handsLab R x m b) :=
  D.weave.tuck (fun j => D.leaf x (s j) 0) (b.hands m)

lemma fasten (hb : b.scan) (a : ℝ) :
    D.chip x b s a = D.weave.act (h.fasten R x m b hb)
      (D.weave.mul (D.hands x b s) (D.leaf x (s none) a)) := by
  rw [Chassis.fasten, D.weave.act_trans, D.weave.act_prod, D.weave.act_refl,
    chip, ← D.weave.tuck_merge _ (b.split m hb), D.weave.tuck_single]
  have e : D.weave.tuck (fun j => D.leaf x (s j) (m.fee a j)) (b.hands m) =
      D.hands x b s := by
    refine D.weave.tuck_congr _ _ _ fun j hj => ?_
    cases j
    · simp at hj
    · rfl
  rw [e]
  rfl

end Vox
end

section

variable {ι : Type*} [Fintype ι] {X Y Z : Lab K} {A B C : ι → Lab K}
  (p : Parts X A) (q : Parts Y B) (r : Parts Z C)
  (e : ∀ i, Gate ((A i).prod (B i)) (C i))

lemma Weaver.weave_halves {D : Lab K → Type*} (W : Weaver D)
    (a : ∀ i, D (A i)) (b : ∀ i, D (B i)) (c : ∀ i, D (C i))
    (eq : ∀ i, c i = W.act (e i) (W.mul (a i) (b i))) :
    W.weave r c = W.act ((p.prod q).congrGate r e)
      (W.mul (W.weave p a) (W.weave q b)) := by
  let g := (p.prod q).congrGate r e
  apply Weaver.tile_injective g.surjective
  rw [W.tile_act]
  change _ = W.tile (fun t => g.symm (g t)) _
  simp only [g.symm_apply_apply]
  rw [W.tile_mulPayload, W.tile_weave, W.tile_weave, W.tile_weave,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eq, W.tile_act, W.tile_mul]
  congr 1
  funext t
  unfold g
  rw [Parts.get_congrGate, Gate.symm_apply_apply, Parts.prod_get]

end
end OAI.NumberTheory.Langlands.LatticeModifications
