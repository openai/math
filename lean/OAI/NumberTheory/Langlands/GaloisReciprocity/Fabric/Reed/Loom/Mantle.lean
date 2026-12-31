module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Mantle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Wrap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.FirePush
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# A mantle for the low deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (l : L.base.Lenses) {M N ε : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
private theorem clouds (hx : X.Active) (hs : X.side = .high)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (x : L.Cut X i) (he : L.base.fuel x ≤ ε)
    (z : S.Flag i) (hz : z.InRange (-N) N) :
    Nonempty ((L.folio l .low).Cloud x z (L.wrapped x z M) M N ε) := by
  let size {w : ℝ} (hw : X.otherMass < w) : NNReal := ⟨w,X.otherMass_nonneg.trans hw.le⟩
  let v (w : ℝ) : Score2 (Skin c A b i w) :=
    if h : X.otherMass < w then L.wrap x z ⟨w,X.otherMass_nonneg.trans h.le⟩ M else 0
  have hv {w : ℝ} (hw : X.otherMass < w) :
      v w = L.wrap x z ⟨w,X.otherMass_nonneg.trans hw.le⟩ M := dite_eq_left hw
  have d (w : NNReal) (hw : X.otherMass < w) :
      Dom (L.coat .low w) (L.wrapped x z M) (L.wrap x z w M) := by
    rw [← show X.side.flip = .low by rw [hs]; rfl]
    exact L.wrap_coat x z w hx hm hw
  refine ⟨⟨v,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro w
    unfold v
    split
    · exact L.wrap_range _ _ _ hx hm hz
    · exact ⟨Score.constant_mono (neg_nonpos.mpr (add_nonneg hm hn)),
        Score.constant_mono (add_nonneg hm hn)⟩
  · intro w hw t
    rw [hv hw]
    intro Y hy
    exact le_trans (L.coat_covers .low (size hw) _ Y hy) (d (size hw) hw t)
  · intro w hw t
    rw [hv hw]
    exact le_trans (L.coat_lower .low (size hw) _) (rk_mono (d (size hw) hw t))
  · intro w hw
    rw [hv hw]
    exact L.wrap_mean x z _ hx hm hw he
  · intro w hw
    rw [hv hw]
    exact L.wrap_cost x z (size hw) hx hm hz hw he
  · intro p u w hu hw t
    rw [hv (hu.trans_le hw),hv hu]
    exact L.wrap_rad x z (size (hu.trans_le hw)) hx hm p (v := size hu) hw t
  · intro g hg h w t
    rw [← twist_eq]
    unfold v
    split
    · exact L.wrap_twist x z (size (w := w) ‹_›) hx hm g hg h t
    · exact Fixes.zero _ t

private theorem sheet (hx : X.Active) (hm : 0 ≤ M)
    (p : Port i j) (x : L.Cut X i) :
    (L.canvas l).board.run p ((L.canvas l).out M x) =
      resize X.mass M (L.flash ((L.base.slot X).push p x)) := by
  rw [resize_eq hx.pos hm,Surface.out,Rack.run_add,Rack.run_scale,Rack.run_constant]
  exact congrArg (fun y => y.scale (2*M) + Score2.constant (-M))
    (L.fire_push p x hx.pos).symm

theorem mantle : (L.folio l .low).Mantle where
  cover {_} y {_} hy {w} hw :=
    ⟨L.coat .low ⟨w,hw.le⟩ y, L.coat_covers .low ⟨w,hw.le⟩ y, L.coat_upper .low ⟨w,hw.le⟩ hy⟩
  cloud {X} hx hs {_ _ _ f g} _ {_ _ _} hm hn x he z hz := by
    rw [L.sheet l hx hm]
    have h : L.base.fuel ((L.base.slot X).push f x) = L.base.fuel x := by
      rw [Surface.fuel,Fee.bill_push]; rfl
    exact L.clouds l hx hs hm hn _ (h.le.trans he) _ (S.run_inRange g hz)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
