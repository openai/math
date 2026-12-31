module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pump
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.DigitTest

/-!
# Paying a surface offer

An active scene is close enough to use the shallow weather, by polynomial
tags at the parameter and errors divisible by it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


open Polynomial in
lemma Trait.offset_dvd_watermark {E : Type} [CommRing E] [Algebra R.k E]
    (T : Trait S) (N : Precision S) (t : E) (e i) :
    t ∣ T.offset N t e i := by
  have h : X ∣ T.q i := by
    simpa only [sub_zero, map_zero] using (dvd_iff_isRoot.mpr (T.vanishes i))
  apply dvd_add
  · simpa only [aeval_X] using! map_dvd (aeval t) h
  · refine dvd_mul_of_dvd_left ?_ _
    cases N i with
    | none => exact dvd_zero _
    | some n => exact dvd_pow_self _ n.2.ne'

namespace Ordnance
variable {F : FieldOver R.toGround} {C : Scene S F} {t : unitBall F.K}

lemma Active.boats (h : A.Active C t) :
    C.TagsNear (.residual S F) A.depth := by
  obtain ⟨e,he⟩ := h.compatible
  intro i
  obtain ⟨q,hq⟩ := A.T.offset_dvd_watermark A.N t e i
  rw [he i,hq,show ((Scene.residual S F).tag i).α = R.p from rfl,sub_right_comm,
      sub_self,zero_sub]
  apply neg_mem <| Tags.teich_integralDepth.mpr ?_
  rw [← h.depth,neg_neg,Real.exp_log (norm_pos_iff.mpr h.nonzero)]
  exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) q.property)
end Ordnance

namespace Watermark

structure Keys (S : Shape R) : Prop where
  pixel : Pixel S
  head : Head S

variable {F : FieldOver R.toGround} {C : Scene S F} {t : unitBall F.K}

def Wakes (R : Roster) : Prop :=
  ∃ (F : FieldOver R.toGround) (t : unitBall F.K), t ≠ 0 ∧ ‖t‖ < 1

lemma wakes (act : A.Active C t) : Wakes R :=
  ⟨_,_,act.nonzero,act.small⟩

namespace Surface
variable {D : Setting R}

lemma viable (p : Surface D S) (k : Keys S) (hw : Wakes R) : p.axle.Viable := by
  obtain ⟨_,_,hn,hs⟩ := hw
  exact ⟨_,_,_,_,p.weather k.pixel k.head hn hs rfl⟩

lemma read (p : Surface A.D S) (k : Keys S) {X : A.Rig} {d}
    (h : X.Pumped p.axle d) (act : A.Active C t)
    (x : C.Strings) (i) :
    X.M.read X.r t x i d = (p.basin A.depth).stoneHeight x i :=
  h.read act (p.weather k.pixel k.head act.nonzero act.small act.depth)
    (p.compatible A.positive (act.boats.mono (half_lt_self A.positive).le)) x i

end Surface
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
