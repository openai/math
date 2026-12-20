/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Pocket

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {pair : Pair} {X : Wind z} {Y : Flurries z pair}
variable {Z : Core z} {R : Wind z} {T : Flurries z pair}

variable {p : HPrime} {L H t : Slot} {k : ℕˢ}

/-- Twist in enter. -/
def twist (z : Archive) := z.main.powMat z.vf.p₀ (- (z.vf.offset : ℤˢ))

/-- enterY in canonical mode at a large prime. -/
def glint (z : Archive) (s : Slot) (p : HPrime) :=
  (z.main.verY s p .canon .canon (twist z)).comp (z.main.ey s p z.vf.W.v)

def gleam (p : HPrime) (U : z.vf.space.Sub) :=
  (z.main.sec z.vf.W.v).red p (z.vf.source z.vf.W.v U)

theorem glint_pair (hl : z.main.Live L) (hh : z.main.Live H)
    (ls : s ≤ L) (ht : t ≤ H)
    (big : 1 ≺ p.num) (pairing : z.main.Pairing s t p k) :
    (z.main.loOn s t L p).comp (glint z L p) =
      (z.main.hiOn s t H p).comp (glint z H p) := by
  have i : z.main.k.IntegralAt p (twist z) :=
    z.main.integralAt_powMat_other (by rintro rfl; xtrop only [big,z.vf.num₀]) _
  have a := z.main.okLocal_vertical.mpr i
  have c := z.main.coherent_vertical p (twist z)
  obtain ⟨f,g⟩ := z.main.beam_commOn pairing hl ls hh ht a a c c (by standardize; intros; rfl)
  unfold glint Plates.verY
  rw [← Hom.comp_assoc,← f,Hom.comp_assoc,
    z.main.lensOn_ey pairing hl ls hh ht z.vf.exp_width,
    ← Hom.comp_assoc,g,Hom.comp_assoc]

variable [SQ.Tight]

theorem glint_fee (U : z.vf.space.Sub) (hs : s.Good pin)
    (hp : z.main.Has p) (big : 1 ≺ p.num) (m : pin.Mod p.num) :
    let A := (glint z s p).image (gleam p U)
    let B := z.main.paint s p .canon (z.vf.loose s U)
    A ≤ B ∧ B.leak A = fee s U p := by
  have pay : p ∈ z.vf.roof.pays := (z.vf.pays_iff p).mpr ⟨hp,fun h => by xtrop only [m,h.1]⟩
  have coat := z.vf.coat_big big
  have v := SQ.Tight.spec_enter z.vf (fine z hs) hp
  have ls : z.main.Live s := by xtrop only [hs]
  have a :
      let A := (z.vf.enterY s p).image (gleam p U)
      let B := (z.vf.skin s).red p (z.vf.loose s U)
      A ≤ B ∧ B.leak A = fee s U p := by
    dsimp only
    refine ⟨v.red_maps le_rfl,?_⟩
    rw [fee,ite_eq_left pay,v.refund_eq,(z.vf.skin s).red_bot hp]
    simp only [Hom.pass,sup_bot_eq]
    rfl
  unfold SQ.Setup.enterY SQ.Setup.skin at a
  rw [z.main.slot_red ls hp 0 (by rw [coat]; exact z.main.valid_canon),coat] at a
  exact a

omit [SQ.Tight] [PlaceAPI] in
theorem glint_bot (hs : s.Good pin) (hp : z.main.Has p) :
    z.main.paint s p .canon ⊥ = ⊥ := by
  have e := (z.main.slot s 0 .canon).red_bot hp
  rw [z.main.slot_red (M:=.canon) (s:=s) (by xtrop only [hs]) hp 0 z.main.valid_canon] at e
  exact e

theorem Kindled.junction [SQ.Soundness] (h : Kindled X Z) :
    Junction (extract Z) (purse Z) where
  legal := by legal
  nonneg _ p _ := purse_nonneg _ _ p
  sum hs := h.sum_purse hs
  lowHigh {L H s t p k} l r ls rt big m pair u := by
    dsimp only
    by_cases w : u ≤ dial.hi
    · rw [h.cutY l,h.cutY r]
      obtain ⟨a,e⟩ := glint_fee (Z.cut u) l pair.has big m
      obtain ⟨b,f⟩ := glint_fee (Z.cut u) r pair.has big m
      have g := glint_pair (by xtrop only [l]) (by xtrop only [r]) ls rt big pair
      constructor
      · apply le_trans (Sub.leak_anti_right _ (Hom.image_mono _ b))
        rw [← Hom.image_comp,← g,Hom.image_comp]
        exact (Hom.leak_image_le ..).trans (e.trans_le (h.fee_le _ _ w))
      · apply le_trans (Sub.leak_anti_right _ (Hom.image_mono _ a))
        rw [← Hom.image_comp,g,Hom.image_comp]
        exact (Hom.leak_image_le ..).trans (f.trans_le (h.fee_le _ _ w))
    · have v : amplitude < u := dial_mesh.hi ▸ not_le.mp w
      rw [(dial_box (h.onY _)).high v, (dial_box (h.onY _)).high v,
        glint_bot l pair.has, glint_bot r pair.has, Hom.image_bot, Hom.image_bot, Sub.leak_self]
      exact ⟨purse_nonneg ..,purse_nonneg ..⟩

end OAI.NumberTheory.RankCircuits.VF.Forge
