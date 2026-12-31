module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KTest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Tooth layer stability under indistinguishable cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Cube Supply
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {m : I → Marker}

private abbrev gage (s : Station I) (p : Lamps M) (m : I → Marker) : Fog I where
  U := s.U
  p i := (p i).film
  u := s.unit m
  pos := s.unit_pos m

lemma Battery.inv {X : Battery M} {U V : ∀ i, (p i).Cut (X i)}
    (good : ∀ᶠ i in s.U.f, (p i).Good) (r : RankOne M s.U E) :
    Ble s p m (fun i => (p i).wr (U i) (E i)) (fun i => (p i).wr (V i) (E i)) ↔
      Ble s p m U V := by
  apply tendsto_congr'
  filter_upwards [good,r] with i g h
  rw [g.ν_defect_wr, h, mul_one]

variable [sav : Serre.Available.{0}]

private theorem below {X : ∀ i, (p i).C} (U V : ∀ i, Sb (X i)) :
    (gage s p m).fuse.cut U ≤ (gage s p m).fuse.cut V ↔ Ble s p m U V :=
  (gage s p m).cut_le U V

private theorem gauge_iff (f : ∀ j, StepOp (Y j) E) (D : I → Vtx n → Tokens) (k)
    (P Q : Vtx n → Plate p) :
    let F := (gage s p m).fuse
    LayerTest _
        (fun v w e => F.map (fun i => spoke p f i (D i) v w e))
        (fun v => F.cut (fun i => (P v).wr i (D i v) (E i)))
        (fun v => F.cut (fun i => (Q v).wr i (D i v) (E i))) k ↔
      Small s p m (fun i => tooth f P Q i (D i) k) :=
  (gage s p m).gap_test _ (fun i => spoke p f i (D i))
    (fun i v => (P v).wr i (D i v) (E i)) (fun i v => (Q v).wr i (D i v) (E i)) k

include sav
theorem tooth_clone {x : Vtx n → Qty} (f : ∀ j, StepOp (Y j) E)
    {D : I → Vtx n → Tokens} {P Q R T : Vtx n → Plate p}
    (good : ∀ᶠ i in s.U.f, (p i).Good) (r : RankOne M s.U E)
    (marks : ∀ v, OrdMark s (x v) (fun i => D i v) m)
    (hi : ∀ v, OrdLE s (x v) (P v) (R v) ∧ OrdLE s (x v) (R v) (P v))
    (lo : ∀ v, OrdLE s (x v) (Q v) (T v) ∧ OrdLE s (x v) (T v) (Q v))
    (k : ℕ) :
    Small s p m (fun i => tooth f P Q i (D i) k) ↔
    Small s p m (fun i => tooth f R T i (D i) k) := by
  refine (gauge_iff f D k P Q).symm.trans (Iff.trans ?_ (gauge_iff f D k R T))
  let F := (gage s p m).fuse
  let cut (A : Vtx n → Plate p) v := F.cut (fun i => (A v).wr i (D i v) (E i))
  have cut_eq (A B : Vtx n → Plate p)
      (both : ∀ v, OrdLE s (x v) (A v) (B v) ∧ OrdLE s (x v) (B v) (A v)) :
      cut A = cut B := by
    funext v
    rw [le_antisymm_iff]
    constructor
    · exact (below ..).mpr ((Battery.inv good r).mpr ((both v).1 _ _ (marks v)))
    · exact (below ..).mpr ((Battery.inv good r).mpr ((both v).2 _ _ (marks v)))
  change LayerTest _ _ (cut P) (cut Q) k ↔ _
  rw [cut_eq _ _ hi, cut_eq _ _ lo]

/-- Either boundary bound automatically comes with its reverse. -/
lemma complement_bounds {x} {P Q : Plate p} {a : Scalars p}
    (on : OrdLE s x ⊤ P) (kill : OrdLE s x (P.push a) Q) :
    OrdLE s x P ⊤ ∧ OrdLE s x ((⊤ : Plate p).push a) Q := by
  constructor
  · intro A m _
    exact (below ..).mp ((gage s p m).cut_mono (.of_forall fun _ => le_top))
  · intro A m mark
    apply (below ..).mp
    refine le_trans ?_ ((below ..).mpr (kill _ _ mark))
    unfold Plate.push Plate.cut
    rw [Fuse.cut_push,Fuse.cut_push]
    exact Mor.push_mono _ ((below ..).mpr (on _ _ mark))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
