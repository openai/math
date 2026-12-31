module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BiOrd
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports

/-!
# Replaying a mirror
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Lander
open Pillar (Orchard Annual Cash addC Button)
open scoped Ac

variable {I σ : Type} {M : Machine I} {p p' : Lamps M}
    {s : Station I} {h : Holders p} {h' : Holders p'} {O : Orchard σ}
    {q : Period s h O}
    {k : q.Mount h'}

abbrev stickerPlate (q : Period s h O) (a : O.Fee) :=
  q.annual.plate 0 a

lemma moves {x a t} (r : q.Sound)
    (post : ∀ {A m}, OrdMark s x A m → q.annual.Post 0 A m)
    (v : O.Valid a) (ht : 0 ≤ t) :
    BiOrd s x (q.stickerPlate (addC a t)) ((q.stickerPlate a).push (q.scalar t)) ∧
    BiOrd s x (q.stickerPlate a) ((q.stickerPlate (addC a t)).pull (q.scalar t)) := by
  have f := fun {A m} (o : OrdMark s x A m) => r.mirror (post o) a v t ht
  have up : OrdLE s x ((q.stickerPlate a).push (q.scalar t)) (q.stickerPlate (addC a t)) :=
    fun _ _ o => Annual.ble_of_incl r.valid (f o).1
  exact ⟨⟨fun _ _ o => Annual.ble_of_incl r.valid (f o).2.1,up⟩,up.adjoint,
    fun _ _ o => Annual.ble_of_incl r.valid (f o).2.2⟩

local notation "w" => q.mounted k

lemma Paired.focus [PrintingKit] [PeriodKit] {x a} (e : q.Paired k)
    (g : q.Good) (g' : (w).Good)
    (post : ∀ {A m}, OrdMark s x A m → (w).annual.Post 0 A m)
    (v : O.Valid a) (pos : 0 ≤ q.W) (le : q.W ≤ k.W)
    {u : Scalars p'}
    (choice : (w).scalar (k.W - q.W) = u ∨
      (q.W = k.W ∧ ∀ P : Plate p', P.pull u = P)) :
    BiOrd s x (q.castPanel h' a).screen ((w).stickerPlate a) ∧
    BiOrd s x (q.castPanel h' (addC a q.W)).screen
        (((w).stickerPlate a).push ((w).scalar q.W)) ∧
    BiOrd s x (q.castPanel h' (addC a q.W)).screen
        (((w).stickerPlate (addC a k.W)).pull u) := by
  refine ⟨e.replay g g' v, ?_⟩
  have valid := v.shift g.sound pos
  have play := e.replay (x := x) g g' valid
  have s' := PeriodKit.sound g'
  refine ⟨play.trans (moves s' post v pos).1,?_⟩
  have b := (moves s' post valid (sub_nonneg.mpr le)).2
  have z : addC (addC a q.W) (k.W - q.W) = addC a k.W := by
    funext i; simp [addC,add_assoc]
  rcases choice with rfl|⟨eq,d⟩
  · apply play.trans; rwa [z] at b
  · rw [d,← eq]
    exact play

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
