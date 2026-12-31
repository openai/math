module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.PrismWide
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.PrismStrip

/-!
# Sending bounded flags to local lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [Full R] (v : R.Place)
    [v.canSpec.Good] (A B : R.Bundle)

def liftAt (F : Score A.Cut) : v.Lat A :=
  (v.canSpec.prism A).send F

namespace LiftAt

variable {A B} {F : Score A.Cut} {G : Score B.Cut} {a b : ℝ}

theorem sends (h : F.Bounded) :
    (v.canSpec.prism A).Sends F (liftAt v A F) :=
  Prism.sends_bounded _ h

theorem rank (h : F.Bounded) :
    Ranked.rk (liftAt v A F) = F.mean := by
  simpa only [Place.Lat.rank_zero, sub_zero] using (sends v h).rk_sub

theorem bounds (h : F.InRange a b) :
    v.scalarLat A a ≤ liftAt v A F ∧ liftAt v A F ≤ v.scalarLat A b :=
  (sends v (F := F) ⟨_,_,h⟩).bounds h

theorem mono {G : Score A.Cut} (hf : F.Bounded) (hg : G.Bounded) (h : F ≤ G) :
    liftAt v A F ≤ liftAt v A G :=
  (sends v hf).mono (sends v hg) h

theorem addConst (hf : F.Bounded) (t : ℝ) :
    liftAt v A (F.addConst t) = BT.shift (liftAt v A F) t :=
  ((sends v hf).addConst t).send_eq

theorem zero (A : R.Bundle) : liftAt v A 0 = 0 :=
  (v.canSpec.prism A).sends_zero.send_eq

theorem strip_le (hf : F.InRange a b) (t) (ht : a ≤ t) :
    v.canSpec.strip a t A (F.ge t) ≤ liftAt v A F := by
  rw [← v.canSpec.strip_prism A ht]
  exact (sends v ⟨_,_,hf⟩).strip_le_of_lower (bounds v hf).1 le_rfl

theorem le (hf : F.InRange a b) (hab : a ≤ b) {z : v.Lat A}
    (h : ∀ t, a ≤ t → t ≤ b → v.canSpec.strip a t A (F.ge t) ≤ z) :
    liftAt v A F ≤ z := by
  apply ((sends v ⟨_,_,hf⟩).wide hf hab le_rfl).2
  rintro _ ⟨t,⟨hat,htb⟩,rfl⟩
  refine le_trans ?_ (h t hat htb)
  rw [← v.canSpec.strip_prism A hat,
    ← Prism.sup_strip_left _ (show t-(b-a) ≤ a by linarith)]
  exact le_sup_left

omit [Full R] [v.canSpec.Good] in
lemma of_bounds {x : v.Lat A}
    (h : v.scalarLat A a ≤ x ∧ x ≤ v.scalarLat A b) (hab : a ≤ b) :
    ∃ X, v.grow a b A X = x := by
  obtain ⟨X,hX⟩ := (v.growEquiv a b A).surjective
    ⟨x,by rw [min_eq_left hab]; exact h⟩
  exact ⟨X,congrArg Subtype.val hX⟩

private theorem natural_aux (hf : F.InRange a b) (hg : G.InRange a b) (hab : a ≤ b)
    (f : Mor A.obj B.obj)
    (k : ∀ t, (A.map B f).push (F.ge t) ≤ G.ge t) :
    (liftAt v A F).form.Integral (liftAt v B G).form (A.map B f) := by
  obtain ⟨X,hX⟩ := of_bounds v (bounds v hf) hab
  obtain ⟨Y,hY⟩ := of_bounds v (bounds v hg) hab
  rw [← hX, ← hY, Place.integral_grow_iff, Mor.push_le_iff,
    ← v.grow_le_grow, hX]
  apply le v hf hab
  intro t ht _
  have hlo := v.canSpec.strip_lower a t A (F.ge t)
  rw [min_eq_left ht] at hlo
  obtain ⟨Z,hZ⟩ := of_bounds v ⟨hlo,(strip_le v hf t ht).trans (bounds v hf).2⟩ hab
  rw [← hZ, Place.grow_le_grow, ← Mor.push_le_iff, ← Place.integral_grow_iff, hZ, hY]
  have h := (v.canSpec.integral_strip a t A B f (k t)).seq
    (show Form.Integral _ (liftAt v B G).form (aid _) from
      (Form.le_iff ..).mp (strip_le v hg t ht))
  rwa [Mor.seq_aid] at h

theorem natural (hf : F.Bounded) (hg : G.Bounded)
    {f : Mor A.gen B.gen} (h : A.Integral B f)
    (k : ∀ t, f.push (F.ge t) ≤ G.ge t) :
    (liftAt v A F).form.Integral (liftAt v B G).form f := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨r,hr,hF⟩ := hf.exists_inRange
  obtain ⟨s,hs,hG⟩ := hg.exists_inRange
  exact natural_aux v (a := -(r+s)) (b := r+s)
    (hF.mono (by linarith) (by linarith)) (hG.mono (by linarith) (by linarith))
    (by linarith) f k

end LiftAt
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
