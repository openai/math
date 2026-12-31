module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.QuoteWorld
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.PilotCopies
import OAI.NumberTheory.Langlands.BlochKato.World.Bare
import OAI.NumberTheory.Langlands.BlochKato.Landing
import OAI.NumberTheory.Langlands.BlochKato.Cart.Temp
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Thermal identification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open ArithmeticGeometry.Langlands

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)

open ArithmeticIntersections Packet Mark Section Pressure

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)

open _root_.MeasureTheory ProbabilityTheory Lab

variable [HaveMarker]

variable {W b}

lemma Panels.Aligned.law_waves {heat : Heat W.Ext} {d : PosReal} {M : ℕ}
    [E.R.Ambient] {Z : b.Panels s} (hz : Z.Aligned W heat d) (hm : 0 < M)
    (q : Mark.Place (b.row n M)) (i : b.Lamp (C.F n)) :
    (b.waves W heat d q i).law = gaussianReal 0 1 := by
  refine Score.law_unique _ ⟨inferInstance, fun t => ?_⟩
  have h : (Z n M (b.read i)).law = gaussianReal 0 1 := (hz.basic hm).law _
  have neg : (Z n M (b.read i)).law.map Neg.neg = gaussianReal 0 1 := by
    rw [h, gaussianReal_map_neg,neg_zero]
  have one : (Z n M (b.read i)).law.real Set.univ = 1 := by rw [h]; simp
  rw [← neg,map_measureReal_apply measurable_neg measurableSet_Ici,
      show Neg.neg ⁻¹' Set.Ici t = Set.Iic (-t) by ext x; change t ≤ -x ↔ x ≤ -t; constructor <;> intro <;> linarith,
      ←Set.compl_Ioi,measureReal_compl measurableSet_Ioi,one,
      Score.law_real_Ioi,World.rk_dual]
  apply congrArg
  calc
    _ = W.mega.space.len (W.marker.putCut q ((Z n M (b.read i)).gt (-t))) := by
      rw [W.marker.len_putCut]
      rfl
    _ = _ := by rw [← hz.align hm]; rfl


open EN
variable [Fam.BasicAPI] [StabilizeAPI] {S : Roll K}
    {H : W.Booth (C.surface S n)} {heat : Heat W.Ext}

variable (b) in
omit [HaveMarker] in
abbrev flat {k} (p : Mark.Place (rep k (b.lab n))) : Mark.Place (b.row n (2^k)) :=
  p.trans (repFlatten (b.lab n) k).toEquiv

lemma waves_copy (hk : (H.kit heat).Valid) (d : PosReal)
    {k} (p : Mark.Place (rep k (b.lab n))) (i : b.Lamp (C.F n)) :
    b.waves W heat d (b.flat p) i =
      ((H.kit heat).temp p (((b.lamp C S n).t i).copies k)).scale (repScale d k) := by
  have ht : ((b.lamp C S n).t i).Good := Marker.Tag.good_tone _ (by positivity)
  rw [← hk.cart.temp_smul p (ht.copies k) (repScale_pos d k).le]
  let u := b.tag n (b.read i)
  have eq : repScale d k • ((b.lamp C S n).t i).copies k =
      Tone.pull (repFlatten _ k) (u.pilot (2^k) d) := u.tone_pilot d k
  rw [eq, hk.cart.temp_pull p _ (u.good_pilot _ _)]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
