module

public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.WireSys.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueContinuous
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.Iso.BasedIso

/-!
# Translation laws on horizontal resolutions

Assume the action scales degree on wires and the resolution is valid.
For the deterministically chosen lift `translate` we record its key
properties: it does lift, preserves rank and scales degrees, and
recovers the action up to based tensor isomorphism.

Use `hs.translate hv`, where `hs : D.ScalesDegree`, `hv` validity.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]

variable (D : R.wires.SubRightAct (TimeGroup G)) (c : Bool)

section
local notation "H" => D.sub.horiz c
local notation "tr" => D.translate c

/-- Laws of the lift to a horizontal resolution. -/
structure TranslateLaw : Prop where
  lifts (z) : (H).Lifts (H).toArithModel (D.action.act z) (tr z)
  rank (z X) : (H).R.rank ((tr z).g X) = (H).R.rank X
  affine (z) : (tr z).Affine z.scale 0
  one : Nonempty ((tr 1).Iso (.id _))
  seq (z t) : Nonempty (((tr z).seq (tr t)).Iso (tr (z*t)))

end

variable {D c}

local notation "H" => D.sub.horiz c
local notation "tr" => D.translate c

section

variable (v : (D.sub.horiz c).Valid c)
include v

private theorem iso [BasedUniqueAPI] (f g : BasedTMap (H).F (H).F)
    {a b} (hf : f.Affine a 0) (hg : g.Affine b 0)
    (e : ∀ ⦃X⦄ (p : D.sub.sys.pred X), f.cut ((H).cut p) = g.cut ((H).cut p)) :
    Nonempty (f.Iso g) := by
  refine (f.nonempty_iso_iff g v.generates (fun _ => hf.continuousForms)
    (fun _ => hg.continuousForms)).mpr ?_
  intro X p
  obtain ⟨p,rfl⟩ := v.full p
  exact e p

end

theorem ScalesDegree.translate [BasedTestAPI] [BasedLiftAPI c] [BasedUniqueAPI]
    (hs : D.ScalesDegree) (v : (H).Valid c) : D.TranslateLaw c := by
  refine ⟨hs.translate_lifts v, hs.translate_rank v, hs.translate_affine v, ?_, ?_⟩
  · refine iso v _ _ (hs.translate_affine v 1) (b := 1) ?_ ?_
    · intro X
      rw [one_mul, zero_mul, add_zero]; rfl
    · intro X p
      rw [hs.translate_lifts v 1, RightAct.act_one_app,
        BasedTMap.id_toBasedAddMap, BasedAddMap.id_cut]
  · intro z t
    refine iso v _ _ (a := t.scale * z.scale) ?_ (hs.translate_affine v _) ?_
    · intro X
      change (H).R.deg ((tr t).c ((tr z).c X)) = _
      rw [hs.translate_affine v t, hs.translate_affine v z]
      ring
    · intro X p
      rw [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut,
        hs.translate_lifts v z, hs.translate_lifts v t,
        hs.translate_lifts v (z*t), RightAct.act_mul_app]

theorem TranslateLaw.seq_inv (h : D.TranslateLaw c) (z) :
    Nonempty (((tr z).seq (tr z⁻¹)).Iso (.id _)) := by
  have k := h.seq z z⁻¹
  rw [mul_inv_cancel] at k
  exact ⟨k.some.trans h.one.some⟩

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
