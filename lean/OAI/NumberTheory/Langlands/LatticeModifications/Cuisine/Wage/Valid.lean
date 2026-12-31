module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch.Turn

/-!
# Receipts are read

Receipt traffic is automatically a valid passage for all mask earnings,
at lit endpoints (recipe assembled).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

open PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I} [Serre.Available.{0}] {U : UFrame I}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

section
variable {p : Lamps M} {w : Wage U p Z}
variable {x y : Qty} {b d : ℚ} {a c : Batch M.N}
variable {f g : Mor (meal U p a) (meal U p c)}

lemma Accord.add (h : w.Accord x b y d f) (k : w.Accord x b y d g) :
    w.Accord x b y d (f+g) := by
  have add {S T} : f.push S ≤ T → g.push S ≤ T → (f+g).push S ≤ T := by
    simp only [← Mor.sends_iff_push]
    intro h k v m
    rw [Mor.add_apply]
    exact T.add_mem (h m) (k m)
  exact ⟨h.src,h.tgt,fun _ => add (h.sends _) (k.sends _),add h.carries k.carries⟩

lemma tick_no (h : w.Accord x b y d f) :
    w.Tick false x b y d f := ⟨h,by simp⟩

lemma tick_zero (j) (l : w.Full x a) (r : w.Full y c) :
    w.Tick j x b y d (0 : Mor (meal U p a) (meal U p c)) :=
  ⟨⟨l,r,by simp,by simp⟩,by simp⟩


lemma tick_kill [U.CI] (h : w.Tick true x b y d f) (z : Z) :
    w.transfer z x b y d f = 0 := by
  apply (w.insert_monic z _ _ _).cancel.mp
  rw [Mor.zero_seq,h.1.insert]
  have : (w.insert z x b a ≫ₐ w.acts z x y f).range ≤ ⊥ := by
    rw [Mor.range_seq,h.1.src.insert_range,h.1.push,h.2 rfl]
    simp [spread]
  exact Mor.ext fun x => by rw [Mor.zero_apply]; exact this ⟨x,rfl⟩

end


variable {D ι : Type} (v : Viewer M) (w : Wage U v.lamp Z)
variable (a : Watch M) (pay : D → ℚ) {s : Station I} {h : Heading D ι} {t : Stamp M}

lemma reader_map (z) (p q) (f) :
    (w.reader v z a pay).map p q f =
      w.transfer z _ _ _ _ (a.turn U v f) := rfl

lemma pass_iff (j p q f) :
    (w.receipts v a pay).pass j p q f ↔
    w.Tick j (a.width p.tag.width) (pay p.tag.yaw) (a.width q.tag.width)
      (pay q.tag.yaw) (a.turn U v f) := Iff.rfl

lemma receipts_read [U.CI] (z) (eu : s.U = U)
    (full : ∀ p, t.LitAt s h p → w.Full (a.width p.tag.width) (a.box p.box))
    (fits : ∀ p, t.LitAt s h p → (plank U v.lamp).ok (glow v.lamp (a.box p.box))) :
    (w.receipts v a pay).ReadsAt (w.reader v z a pay) s h t := by
  constructor
  · intro p q l r
    rw [pass_iff, reader_map, Watch.turn_zero]
    have k : w.Tick true (a.width p.tag.width) (pay p.tag.yaw)
        (a.width q.tag.width) (pay q.tag.yaw)
        (0 : Mor (meal U v.lamp (a.box p.box)) (meal U v.lamp (a.box q.box))) :=
      tick_zero _ (full _ l) (full _ r)
    exact ⟨tick_no k.1,tick_kill k z⟩
  · intro p l
    rw [pass_iff,reader_map,Watch.turn_id]
    exact ⟨tick_no (Accord.id (full _ l) _),(full _ l).transfer_id z _⟩
  · intro p q f g _ _
    simp only [pass_iff,reader_map,Watch.turn_add]
    intro x y
    have k := x.1.add y.1
    exact ⟨tick_no k,x.1.transfer_add z y.1 k⟩
  · intro p q u f g _ lit _
    simp only [pass_iff,reader_map,Watch.turn_seq _ _ _ _ _ (fits _ lit)]
    intro x y
    exact ⟨tick_no (x.1.seq y.1),x.1.transfer_seq z y.1⟩
  · intro p q f _ _
    simp only [pass_iff, reader_map]
    exact fun k => ⟨tick_no k.1,tick_kill k z⟩
  · intro p q f g _ _
    simp only [pass_iff, reader_map]
    intro x y
    rw [eu] at y
    rw [← Watch.turn_same _ _ _ y]
    exact ⟨x,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage
